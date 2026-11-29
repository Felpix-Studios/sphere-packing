#pragma once
#include "../common/cli.hpp"
#include "source_hashes.hpp"

namespace d7 {
inline std::string verifier_identity() {
    std::string manifest = "D7 verifier sources v1\n";
    for (const auto& source : buildinfo::d7_sources) {
        if (util::sha256_file(util::join(cli::package_root(), source.path)) != source.hash)
            throw cli::SystemExit("D7 verifier source changed since build: " + std::string(source.path));
        manifest += std::string(source.path) + " " + source.hash + "\n";
    }
    return util::sha256_hex(manifest);
}
}
