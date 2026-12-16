/*
 * Is each specified equation a premise (direct or transitive) of the
 * last theorem? Track physical slots, including in-place substitutions.
 * With --cut N, row N gives the same conclusion from an independent
 * module. Track the new conclusion itself but drop its old premises.
 * This only records dependency edges. It cannot certify any inference.
 */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint32_t;
using Wide = uint64_t;

static void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid proof stream or target index");
}
static U read_operand() {
    U n = 0;
    for (U k = 0; k < 32; k += 7) {
        int c = getchar_unlocked();
        require(c >= 0 && (k < 28 || c < 16));
        n |= U(c & 127) << k;
        if (c < 128) return n;
    }
    throw std::runtime_error("out-of-range operand");
}

int main(int argc,char** argv) {
    try {
        auto number = [](const std::string& s) {
            require(!s.empty() && s.find_first_not_of("0123456789") == std::string::npos);
            return std::stoull(s);
        };
        bool replacing = argc >= 3 && !strcmp(argv[1], "--cut");
        int start = replacing ? 3 : 1;
        require(argc > start && argc <= start + 64);
        Wide cut = replacing ? number(argv[2]) : 0;
        require(!replacing || cut > 0);
        std::vector<Wide> targets;
        for (int i = start; i < argc; ++i) {
            Wide n = number(argv[i]);
            require(n && (targets.empty() || targets.back() < n));
            targets.push_back(n);
        }
        char header[8];
        require(fread(header,1,8,stdin)==8 && !memcmp(header,"MiPROOF\1",8));
        std::vector<Wide> slots;
        Wide last = 0, index = 0;
        size_t pos = 0;
        constexpr int count[] = {0,1,5,3,3,2,5,5};
        for (;;) {
            int op = getchar_unlocked();
            if (!op) break;
            require(op >= 1 && op <= 7);
            ++index;
            if (index == cut) require(op >= 6);
            if (op == 1) {
                read_operand();
                continue;
            }
            Wide used = 0;
            for (int j = 0; j < count[op]-1; ++j) {
                U k = read_operand();
                if (op >= 6 && k < slots.size()) used |= slots[k];
            }
            if (index == cut) used = 0;
            if (pos < targets.size() && targets[pos] == index)
                used |= Wide(1) << pos++;
            U dest = read_operand();
            if (dest >= slots.size()) slots.resize(size_t(dest)+1);
            last = slots[dest] = used;
        }
        require(getchar_unlocked() == EOF && !ferror(stdin) && pos == targets.size() && cut <= index);
        for (size_t j = 0; j < targets.size(); ++j)
            printf("%llu %s\n", (unsigned long long)targets[j],
                   (last >> j) & 1 ? "reaches" : "unused");
        return 0;
    } catch (const std::exception& e) {
        fprintf(stderr,"reaches: %s\n",e.what());
        return 1;
    }
}
