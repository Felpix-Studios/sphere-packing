# Shared setup of the build and test scripts (POSIX sh). Sourced, not run:
#   HERE=...; . "$HERE/../buildenv.sh"; setup_build
# setup_build sets CXX, FLINT_PREFIX, FLINT_INC, FLINT_LIBS, LZMA_INC, LZMA_LIBS, CXXFLAGS_BASE and LDFLAGS_BASE. A build
# script adds its own -I flags and libraries to them.
#
# Environment you may set:
#   CXX            the C++ compiler (one program name or path, default c++); GCC 11 or newer, or clang
#   FLINT_PREFIX   prefix of FLINT 3 (include/flint/arb.h and lib/libflint); else pkg-config, else
#                  /opt/homebrew, /usr/local, /usr in that order
#   CPPFLAGS, LDFLAGS_EXTRA   extra flags, for example -I and -L for GMP, MPFR or liblzma in a non-standard place
#   WERROR=1       make warnings errors even with GCC (clang always does)
# Linux is untested: no Linux machine was available when this was written.

# sha256_of FILE: the SHA-256 of FILE in lowercase hex.
sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | cut -d' ' -f1
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | cut -d' ' -f1
  elif command -v openssl >/dev/null 2>&1; then
    openssl dgst -sha256 -r "$1" | cut -d' ' -f1
  else
    echo "no sha256sum, shasum or openssl found" >&2
    return 1
  fi
}

# sha256_tree DIR OUTFILE: "HASH  ./path" for every file below DIR, sorted by path.
sha256_tree() {
  (cd "$1" && find . -type f | LC_ALL=C sort | while read -r _f; do
    printf '%s  %s\n' "$(sha256_of "$_f")" "$_f"
  done) > "$2"
}

# copy_package SRC DST: a copy of the package without build products (bin folders under verify/cpp) and .DS_Store files.
copy_package() {
  mkdir -p "$2" || return 1
  cp -R "$1/." "$2/" || return 1
  rm -rf "$2"/verify/cpp/*/bin
  find "$2" -name .DS_Store -exec rm -f {} + 2>/dev/null
  return 0
}

setup_build() {
  CXX=${CXX:-c++}
  if ! command -v "$CXX" >/dev/null 2>&1; then
    echo "C++ compiler '$CXX' not found; set CXX" >&2
    exit 1
  fi
  # FLINT: FLINT_PREFIX, else pkg-config (it also reports GMP and MPFR), else a known prefix.
  FLINT_INC=""
  FLINT_LIBS=""
  if [ -n "${FLINT_PREFIX:-}" ]; then
    :
  elif command -v pkg-config >/dev/null 2>&1 && pkg-config --exists flint 2>/dev/null; then
    for _w in $(pkg-config --cflags flint); do
      case $_w in -I/usr/include) ;; -I*) FLINT_INC="$FLINT_INC -isystem ${_w#-I}" ;; *) FLINT_INC="$FLINT_INC $_w" ;; esac
    done
    for _w in $(pkg-config --libs flint); do
      case $_w in -L/usr/lib|-L/usr/lib64) ;; -L*) FLINT_LIBS="$FLINT_LIBS $_w -Wl,-rpath,${_w#-L}" ;; *) FLINT_LIBS="$FLINT_LIBS $_w" ;; esac
    done
    FLINT_PREFIX=pkg-config
  else
    for _p in /opt/homebrew /usr/local /usr; do
      if [ -f "$_p/include/flint/arb.h" ]; then FLINT_PREFIX=$_p; break; fi
    done
  fi
  if [ -z "${FLINT_PREFIX:-}" ]; then
    echo "FLINT 3 not found (looked for include/flint/arb.h); set FLINT_PREFIX" >&2
    exit 1
  fi
  if [ "$FLINT_PREFIX" != pkg-config ]; then
    if [ ! -f "$FLINT_PREFIX/include/flint/arb.h" ]; then
      echo "FLINT_PREFIX=$FLINT_PREFIX has no include/flint/arb.h" >&2
      exit 1
    fi
    # -isystem /usr/include would break GCC's #include_next, and the directory is searched anyway.
    if [ "$FLINT_PREFIX" != /usr ]; then
      FLINT_INC="-isystem $FLINT_PREFIX/include"
      FLINT_LIBS="-L$FLINT_PREFIX/lib -Wl,-rpath,$FLINT_PREFIX/lib"
      if [ -d "$FLINT_PREFIX/lib64" ]; then FLINT_LIBS="$FLINT_LIBS -L$FLINT_PREFIX/lib64 -Wl,-rpath,$FLINT_PREFIX/lib64"; fi
    fi
    FLINT_LIBS="$FLINT_LIBS -lflint -lmpfr -lgmp"
  fi
  # liblzma (the graph steps read the .xz proof files): pkg-config when it knows it, else -llzma on the default paths.
  LZMA_INC=""
  LZMA_LIBS="-llzma"
  if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists liblzma 2>/dev/null; then
    for _w in $(pkg-config --cflags liblzma); do
      case $_w in -I/usr/include) ;; -I*) LZMA_INC="$LZMA_INC -isystem ${_w#-I}" ;; *) LZMA_INC="$LZMA_INC $_w" ;; esac
    done
    LZMA_LIBS=""
    for _w in $(pkg-config --libs liblzma); do
      case $_w in -L/usr/lib|-L/usr/lib64) ;; -L*) LZMA_LIBS="$LZMA_LIBS $_w -Wl,-rpath,${_w#-L}" ;; *) LZMA_LIBS="$LZMA_LIBS $_w" ;; esac
    done
  fi
  # No fast-math and no FMA contraction: the checkers need strict IEEE binary64.
  CXXFLAGS_BASE="-std=c++17 -O2 -ffp-contract=off -fno-fast-math -Wall -Wextra -Wpedantic -Wshadow"
  # clang: warnings are errors. GCC: warnings are shown only (set WERROR=1 to fail on them).
  if [ "${WERROR:-0}" = 1 ] || "$CXX" --version 2>/dev/null | grep -qi clang; then CXXFLAGS_BASE="$CXXFLAGS_BASE -Werror"; fi
  CXXFLAGS_BASE="$CXXFLAGS_BASE ${CPPFLAGS:-}"
  LDFLAGS_BASE="${LDFLAGS_EXTRA:-}"
  # Threads (the step 26 stage runner and the graph steps use std::thread): glibc before 2.34 needs -pthread.
  if [ "$(uname -s)" = Linux ]; then
    CXXFLAGS_BASE="$CXXFLAGS_BASE -pthread"
    LDFLAGS_BASE="$LDFLAGS_BASE -pthread"
  fi
}
