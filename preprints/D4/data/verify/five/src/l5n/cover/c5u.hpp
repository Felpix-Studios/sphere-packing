#pragma once

namespace l5u {

struct UWork;
UWork *new_uwork();
void free_uwork(UWork *w);
bool prange(UWork &w, const double lo[10], const double hi[10], double *Plo, double *Phi);
bool ubox(UWork &w, const double lo[10], const double hi[10]);
bool ubox_j(UWork &w, const double lo[10], const double hi[10], int j);
bool uclosed(UWork &w, const double lo[10], const double hi[10], int nslab, int maxcalls,
             int *ncalls, int maxbis);

// A call has 1 to 4 determinant intervals in file order. An invalid count
// leaves every array untouched. For a valid count and a failed box setup,
// uslabs marks each requested lane invalid and returns unbounded intervals.
void uslabs(UWork &w, int n, const double ul[4], const double uh[4], double glo[4], double ghi[4],
            bool ok[4], double *pl, double (*sm)[11]);
// Returns false for an invalid count or box. Otherwise inspect out[l][0] for each lane.
bool utest(UWork &w, const double lo[10], const double hi[10], int n, const double ul[4],
           const double uh[4], double out[4][5], double info[6]);

}  // namespace l5u
