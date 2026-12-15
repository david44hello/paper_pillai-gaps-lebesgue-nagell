// Exact verification of the small gaps between perfect powers.
// Version 1.30. 2026-12-15. The complete search includes an independent check of the displayed pairs.
// g++ -std=c++17 -O3 -fopenmp pillai_cert_156.cpp -lgmpxx -lgmp -o pillai
// Run ./pillai --test for small cases and ./pillai --verify for the full ranges.
// OpenMP is optional. Standard output is independent of thread count.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <set>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>


using Integer = mpz_class;
using Pair = std::pair<Integer, Integer>;
using Pairs = std::set<Pair>;
using Count = unsigned long;
static_assert(sizeof(Count) >= 8, "Use a 64-bit unsigned long");

void require(bool condition, const char *why) {
    if (!condition) {
        std::cerr << "ERROR " << why << std::endl;
        std::exit(EXIT_FAILURE);
    }
}

bool prime(Count value) {
    if (value < 2) return false;
    for (Count divisor = 2; divisor <= value/divisor; ++divisor)
        if (value % divisor == 0) return false;
    return true;
}

Integer power(Count base, Count exponent) {
    Integer value;
    mpz_ui_pow_ui(value.get_mpz_t(), base, exponent);
    return value;
}

Count last_base(Count bits, Count exponent) {
    const Integer maximum = power(2, bits) - 1;
    Integer root;
    mpz_root(root.get_mpz_t(), maximum.get_mpz_t(), exponent);
    require(root.fits_ulong_p(), "base overflow");
    const Count end = root.get_ui();
    require(power(end, exponent) <= maximum && power(end+1, exponent) > maximum,
            "incorrect upper endpoint");
    return end;
}

struct Search {
    const char *label;
    Count bits;
    Count least_exponent;
    Count root_degree;
    Count gap;
};

// If value is itself a power, the adjacent powers must still be checked.
// All inputs have value >= 2^5 for cubes, >= 2^17 for squares. Consecutive
// powers on either side are spaced farther apart than the respective gap.
void check_neighbours(const Search &search, const Integer &value, Pairs &hits) {
    Integer root, lower, upper;
    const bool exact = mpz_root(root.get_mpz_t(), value.get_mpz_t(), search.root_degree);
    if (exact) {
        // The closest distinct power is the preceding one.
        const Integer preceding = root-1;
        mpz_pow_ui(lower.get_mpz_t(), preceding.get_mpz_t(), search.root_degree);
        require(value-lower > search.gap,
                "exact power with a potentially close neighbour");
        return;
    }
    mpz_pow_ui(lower.get_mpz_t(), root.get_mpz_t(), search.root_degree);
    ++root;
    mpz_pow_ui(upper.get_mpz_t(), root.get_mpz_t(), search.root_degree);
    require(lower < value && value < upper, "bad bracketing");
    if (value - lower <= search.gap) hits.emplace(lower, value);
    if (upper - value <= search.gap) hits.emplace(value, upper);
}

Pairs scan(const Search &search) {
    Pairs hits;
    Count total = 0;
    for (Count exponent = search.least_exponent; exponent < search.bits; ++exponent) {
        if (!prime(exponent)) continue;
        const Count end = last_base(search.bits, exponent);
        Count visited = 0;
        #pragma omp parallel if(end >= 65536) reduction(+:visited)
        {
            Pairs local;
            #pragma omp for schedule(static)
            for (Count base = 2; base <= end; ++base) {
                check_neighbours(search, power(base, exponent), local);
                ++visited;
            }
            #pragma omp critical
            hits.insert(local.begin(), local.end());
        }
        require(visited == end-1, "incomplete enumeration");
        total += visited;
        std::cout << search.label << " exponent " << exponent << " last_base "
                  << end << " visited " << visited << std::endl;
    }
    std::cout << search.label << " total " << total << std::endl;
    return hits;
}

Pairs high_pairs(Count bits, Count max_gap) {
    std::set<Integer> values;
    for (Count exponent = 5; exponent < bits; ++exponent) {
        if (!prime(exponent)) continue;
        const Count end = last_base(bits, exponent);
        for (Count base = 2; base <= end; ++base) values.insert(power(base, exponent));
    }
    Pairs hits;
    for (auto first = values.begin(); first != values.end(); ++first)
        for (auto second = std::next(first); second != values.end() && *second-*first <= max_gap; ++second)
            hits.emplace(*first, *second);
    std::cout << "high distinct " << values.size() << std::endl;
    return hits;
}

// Entry t is 1 if t^5 + delta is a cube modulo modulus, including zero.
using Table = std::vector<unsigned char>;
Table cube_filter(Count modulus, int delta) {
    Table cube(modulus), filter(modulus);
    for (Count root = 0; root < modulus; ++root)
        cube[root * root % modulus * root % modulus] = 1;
    for (Count base = 0; base < modulus; ++base) {
        const Count square = base * base % modulus;
        const Count fifth = square * square % modulus * base % modulus;
        const long residue = long(fifth) + 2*long(modulus) + delta;
        require(residue >= 0, "negative filter subscript");
        filter[base] = cube[residue % modulus];
    }
    return filter;
}

constexpr std::array<Count,9> factors = {7,9,13,19,31,37,43,61,67};
constexpr Count product() {
    Count result = 1;
    for (Count factor : factors) result *= factor;
    return result;
}
constexpr Count period = product();
static_assert(period < (1UL << 42), "CRT period exceeds the proved bound");
using List = std::vector<Count>;

// A CRT basis element is 1 at its own factor and 0 at all other factors.
Count crt_unit(Count factor) {
    const Count step = period/factor;
    for (Count unit = step; unit < period; unit += step)
        if (unit % factor == 1) return unit;
    require(false, "noncoprime CRT factors");
    return 0;
}

List partial_sums(size_t begin, size_t end, int delta) {
    List sums{0};
    for (size_t index = begin; index < end; ++index) {
        const Count factor = factors[index], unit = crt_unit(factor);
        const Table keep = cube_filter(factor, delta);
        List next;
        for (Count residue = 0; residue < factor; ++residue)
            if (keep[residue])
                for (Count previous : sums)
                    next.push_back((previous + residue*unit) % period);
        sums.swap(next);
    }
    return sums;
}

// Each filter is only a necessary condition. No factorization assumptions
// are required here. The first two table lengths combine three moduli each.
struct Filters {
    Table first, second;
    std::vector<Table> rest;
    explicit Filters(int delta)
        : first(cube_filter(73*79*97, delta)), second(cube_filter(103*109*127, delta)) {
        for (Count modulus : {139*151,157*163,181*193,199*211,223*229,241*271,277*283})
            rest.push_back(cube_filter(modulus, delta));
    }
    bool accepts(Count base) const {
        if (!first[base % (73*79*97)] || !second[base % (103*109*127)]) return false;
        for (const auto &keep : rest)
            if (!keep[base % keep.size()]) return false;
        return true;
    }
};

void check_fifth(Count base, int delta, Pairs &hits) {
    const Integer fifth = power(base,5), candidate = fifth + delta;
    Integer root;
    mpz_root(root.get_mpz_t(), candidate.get_mpz_t(), 3);
    const Integer cube = root*root*root;
    require(cube <= candidate && candidate < (root+1)*(root+1)*(root+1), "bad cube root");
    if (cube == candidate) hits.emplace(std::min(fifth,candidate),std::max(fifth,candidate));
}

Pairs fifth_pairs(Count exclusive_bound, int delta) {
    const List left = partial_sums(0,5,delta), right = partial_sums(5,9,delta);
    const Filters filters(delta);
    Count tested = 0, survivors = 0;
    Pairs hits;
    #pragma omp parallel reduction(+:tested,survivors)
    {
        Pairs local;
        #pragma omp for schedule(static)
        for (size_t index = 0; index < left.size(); ++index) {
            for (Count other : right) {
                Count residue = left[index] + other;
                if (residue >= period) residue -= period;
                for (Count base = residue; base < exclusive_bound; base += period) {
                    if (base < 2) continue;
                    ++tested;
                    if (!filters.accepts(base)) continue;
                    ++survivors;
                    check_fifth(base,delta,local);
                }
            }
        }
        #pragma omp critical
        hits.insert(local.begin(),local.end());
    }
    std::cout << "fifth delta " << delta << " classes " << left.size()*right.size()
              << " tested " << tested << " exact " << survivors << std::endl;
    return hits;
}

void compare(const char *label, const Pairs &hits, const Pairs &expected) {
    for (const auto &[low, high] : hits)
        std::cout << label << " hit " << low << " " << high << " gap " << high-low << std::endl;
    std::cout << label << " pair_count " << hits.size() << std::endl;
    require(hits == expected, "unexpected pair set");
}

// Independent check of the displayed table through its largest listed entry.
// Completeness beyond this interval uses the estimates and the cited theorems.
Pairs small_values() {
    constexpr Count maximum = 100000;
    std::set<Count> values{1};
    for (Count base = 2; base*base <= maximum; ++base)
        for (Count value = base*base; value <= maximum; value *= base)
            values.insert(value);
    Pairs hits;
    for (Count value : values)
        for (Count delta = 1; delta <= 14; ++delta)
            if (values.count(value + delta)) hits.emplace(value, value + delta);
    return hits;
}

void verify_table() {
    const Pairs expected = {
        {8,9}, {25,27}, {1,4}, {125,128},
        {4,8}, {32,36}, {121,125}, {4,9}, {27,32},
        {1,8}, {9,16}, {25,32}, {121,128}, {32761,32768},
        {1,9}, {8,16}, {97336,97344},
        {16,25}, {27,36}, {216,225}, {64000,64009},
        {2187,2197}, {16,27}, {25,36}, {3125,3136}, {3364,3375},
        {4,16}, {2197,2209}, {36,49}, {243,256}, {4900,4913}
    };
    compare("table", small_values(), expected);
}

void self_test() {
    require(!prime(1) && !prime(49) && prime(431), "primality");
    require(last_base(215,5) == (1UL<<43)-1, "fifth powers");
    require(last_base(126,7) == (1UL<<18)-1, "seventh powers");
    Pairs sample;
    for (int value : {60,64,66,100,120,131,132})
        check_neighbours({"test", 12, 5, 3, 6}, Integer(value), sample);
    compare("cube_test", sample, {{60,64},{64,66},{120,125},{125,131}});
    sample.clear();
    for (int value : {999899,999900,1000000,1000100,1000101})
        check_neighbours({"test", 20, 17, 2, 100}, Integer(value), sample);
    compare("square_test", sample, {{999900,1000000},{1000000,1000100}});
    compare("small", scan({"small", 12, 5, 3, 6}), {{27,32},{125,128}});
    compare("small_high", high_pairs(12,6), {});
    require(crt_unit(7)%7 == 1 && crt_unit(67)%67 == 1, "CRT");
    for (int delta : {-14,-5,5,14}) {
        const Table keep = cube_filter(63,delta);
        for (Count base = 0; base < 63; ++base) {
            bool possible = false;
            for (long root = 0; root < 63; ++root)
                if ((power(base,5)+delta-root*root*root) % 63 == 0) possible = true;
            require(bool(keep[base]) == possible, "cube filter");
        }
    }
    require(Filters(-5).accepts(2), "lost 32-5");
    require(Filters(1).accepts(0), "lost zero residue");
}

int main(int argc, char **argv) {
    const std::string mode = argc == 2 ? argv[1] : "";
    require(mode == "--test" || mode == "--verify", "use --test or --verify");
    self_test();
    if (mode == "--verify") {
        verify_table();
        compare("high", high_pairs(90,14), {});
        compare("square", scan({"square", 433, 17, 2, 100}), {{131044,131072}});
        compare("cube", scan({"cube", 126, 7, 3, 14}), {{125,128},{2187,2197}});
        Pairs fifth;
        for (int delta = -14; delta <= 14; ++delta) {
            if (!delta) continue;
            const auto hits = fifth_pairs(1UL<<43, delta);
            fifth.insert(hits.begin(),hits.end());
        }
        compare("fifth", fifth, {{27,32}});
    }
    std::cout << "PASS " << mode << std::endl;
}
