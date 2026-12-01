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
