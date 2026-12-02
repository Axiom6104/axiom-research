// Exact l-complexity ||l t||_l for 1 <= t <= T (Zhang, arXiv:2411.19364).
// Same algorithm as experiments/python/lcomplexity.py::lcomplexity_pruned.
// Usage: lcomplexity l T [outfile]   (outfile: raw bytes, byte t-1 = f(t))
// Build: c++ -O2 -std=c++17 -o lcomplexity lcomplexity.cpp
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char** argv) {
    if (argc < 3) { std::fprintf(stderr, "usage: %s l T [outfile]\n", argv[0]); return 2; }
    const long long l = std::atoll(argv[1]);
    const long long T = std::atoll(argv[2]);
    if (l < 2 || T < 1 || T > 2000000000LL) { std::fprintf(stderr, "bad args\n"); return 2; }
    // lb(t) = min{k >= 1 : l^(k-1) >= t}.  For l = 2 it is computed from the bit
    // length (no table: halves memory, allowing T ~ 1e9 within 1 GB); otherwise tabulated.
    const bool two = (l == 2);
    std::vector<uint8_t> lbtab(two ? 0 : T + 1, 0), f(T + 1, 255);
    if (!two) {
        int k = 1; long long cap = 1;  // cap = l^(k-1)
        for (long long t = 1; t <= T; ++t) {
            while (cap < t) { ++k; cap *= l; }
            lbtab[t] = (uint8_t)k;
        }
    }
    auto LB = [&](long long t) -> int {
        if (!two) return lbtab[t];
        return t == 1 ? 1 : 65 - __builtin_clzll((unsigned long long)(t - 1));
    };
    f[1] = 1;
    unsigned long long checks = 0;
    for (long long t = 1; t <= T; ++t) {
        if (t >= 2) {
            int best = f[t];
            if (best > t) best = (int)t;
            const int lbh = LB((t + 1) / 2);
            for (long long a = 1; a <= t / 2 && LB(a) + lbh < best; ++a) {
                int v = f[a] + f[t - a];
                if (v < best) best = v;
                ++checks;
            }
            f[t] = (uint8_t)best;
        }
        for (long long d = 1; d <= t && l * d * t <= T; ++d) {
            int v = f[d] + f[t];
            if (v < f[l * d * t]) f[l * d * t] = (uint8_t)v;
        }
    }
    int mx = 0;
    for (long long t = 1; t <= T; ++t) if (f[t] > mx) mx = f[t];
    std::printf("l=%lld T=%lld max=%d additive_checks=%llu\n", l, T, mx, checks);
    if (two) {
        // AX-IC-0008 check, in memory: n = 2t, M(n) = ceil(log2 n) - 1 = LB(t) - 1,
        // level(n) = f(t) - M(n), wt(n) = popcount(t).  Claim: wt(n) <= 2^level(n).
        long long viol = 0, first_viol = 0;
        int maxw[64] = {0}; long long cnt[64] = {0};
        for (long long t = 1; t <= T; ++t) {
            int lev = f[t] - (LB(t) - 1);
            int w = __builtin_popcountll((unsigned long long)t);
            if (lev < 0 || lev > 63) { std::fprintf(stderr, "ERROR: level out of range at t=%lld\n", t); return 1; }
            ++cnt[lev];
            if (w > maxw[lev]) maxw[lev] = w;
            if (lev < 6 && w > (1 << lev)) { if (!viol) first_viol = 2 * t; ++viol; }
        }
        std::printf("AX-IC-0008: even n <= %lld: violations=%lld first=%lld\n", 2 * T, viol, first_viol);
        for (int L = 0; L < 64; ++L)
            if (cnt[L]) std::printf("  level %d: count=%lld max_weight=%d\n", L, cnt[L], maxw[L]);
    }
    if (argc >= 4) {
        FILE* fp = std::fopen(argv[3], "wb");
        if (!fp) { std::perror("fopen"); return 1; }
        size_t wrote = std::fwrite(f.data() + 1, 1, T, fp);
        if (wrote != (size_t)T || std::fclose(fp) != 0) {
            std::fprintf(stderr, "ERROR: short write to output file (disk full?)\n");
            return 1;
        }
    }
    return 0;
}
