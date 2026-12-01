// Exact integer complexity C(n) for all n <= N.
//
// Same algorithm as experiments/python/complexity.py::complexity_pruned:
//   * additive splits n = a + (n-a), a <= n/2, scanned in increasing a and
//     stopped exactly once lb[a] + lb[ceil(n/2)] >= best, where
//     lb[m] = min{k : E(k) >= m} and E(k) is the largest integer of
//     complexity <= k (closed form validated in tests/);
//   * multiplicative splits pushed forward as a sieve once a factor is final.
// Integer arithmetic only.  Memory: 1 byte per n (C(n) <= 255 for N < 3^85).
//
// Usage: complexity N [outfile]
//   Prints summary statistics to stdout.  If outfile is given, writes C(n)
//   for n = 1..N as raw bytes (byte n-1 = C(n)).
//
// Build: c++ -O2 -std=c++17 -o complexity complexity.cpp

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "usage: %s N [outfile]\n", argv[0]);
        return 2;
    }
    const long long N = std::atoll(argv[1]);
    if (N < 1 || N > 2000000000LL) {
        std::fprintf(stderr, "N out of range\n");
        return 2;
    }

    // E(k) table with overflow-safe cap.
    std::vector<unsigned long long> E(1, 0);
    for (int k = 1;; ++k) {
        unsigned long long e;
        if (k == 1) e = 1;
        else {
            int m = (k % 3 == 0) ? k / 3 : (k % 3 == 1 ? (k - 4) / 3 : (k - 2) / 3);
            unsigned long long p = 1;
            for (int i = 0; i < m; ++i) p *= 3;
            e = (k % 3 == 0) ? p : (k % 3 == 1 ? 4 * p : 2 * p);
        }
        E.push_back(e);
        if (e >= (unsigned long long)N) break;
    }

    std::vector<uint8_t> lb(N + 1, 0), c(N + 1, 255);
    {
        int k = 1;
        for (long long n = 1; n <= N; ++n) {
            while (E[k] < (unsigned long long)n) ++k;
            lb[n] = (uint8_t)k;
        }
    }

    c[1] = 1;
    unsigned long long total_add_checks = 0;
    for (long long n = 2; n <= N; ++n) {
        int best = c[n];
        if (best > n) best = (int)n;
        const int lb_half = lb[(n + 1) / 2];
        for (long long a = 1; a <= n / 2 && lb[a] + lb_half < best; ++a) {
            int v = c[a] + c[n - a];
            if (v < best) best = v;
            ++total_add_checks;
        }
        c[n] = (uint8_t)best;
        for (long long d = 2; d <= n && d * n <= N; ++d) {
            int v = c[d] + best;
            if (v < c[d * n]) c[d * n] = (uint8_t)v;
        }
    }

    // Summary: max complexity, and checks of C(2^a 3^k) = 2a + 3k in range.
    int maxc = 0;
    for (long long n = 1; n <= N; ++n) if (c[n] > maxc) maxc = c[n];
    long long smooth_checked = 0, smooth_fail = 0;
    for (long long p2 = 1, a = 0; p2 <= N; p2 *= 2, ++a)
        for (long long m = p2, k = 0; m <= N; m *= 3, ++k)
            if (a + k >= 1) {
                ++smooth_checked;
                if (c[m] != 2 * a + 3 * k) {
                    ++smooth_fail;
                    std::printf("SMOOTH_MISMATCH n=%lld a=%lld k=%lld C=%d\n", m, a, k, c[m]);
                }
            }
    std::printf("N=%lld max_C=%d additive_checks=%llu smooth_checked=%lld smooth_fail=%lld\n",
                N, maxc, total_add_checks, smooth_checked, smooth_fail);

    if (argc >= 3) {
        FILE* f = std::fopen(argv[2], "wb");
        if (!f) { std::perror("fopen"); return 1; }
        size_t wrote = std::fwrite(c.data() + 1, 1, N, f);
        if (wrote != (size_t)N || std::fclose(f) != 0) {
            std::fprintf(stderr, "ERROR: short write to output file (disk full?)\n");
            return 1;
        }
    }
    return 0;
}
