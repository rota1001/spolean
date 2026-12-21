/* Functions without memory for the low spec printer. Compiled with
 * -DTEST_MAIN, this file prints Lean #guard lines that compare the low specs
 * with the results of the compiled C code. */

int count_down(int n) {
    int steps = 0;
    while (n > 0) {
        n = n - 1;
        steps = steps + 1;
    }
    return steps;
}

unsigned gcd(unsigned a, unsigned b) {
    while (b != 0) {
        unsigned t = a % b;
        a = b;
        b = t;
    }
    return a;
}

int clamp(int x, int lo, int hi) {
    if (x < lo)
        x = lo;
    if (x > hi)
        x = hi;
    return x;
}

int find_first(unsigned mask) {
    int i = 0;
    for (; i < 32; i++)
        if (mask & (1u << i))
            break;
    return i;
}

/* Nested loops, and a variable that the inner loop does not change. */
unsigned sum_upto(unsigned n) {
    unsigned s = 0;
    for (unsigned i = 0; i < n; i++)
        for (unsigned j = 0; j <= i; j++)
            s += j + n;
    return s;
}

/* Narrow types, casts and select. */
int narrow(signed char a, unsigned short b) {
    int x = a < 0 ? -a : a;
    unsigned char y = (unsigned char)(b >> 3);
    return x * 7 + y;
}

/* A loop that breaks with two values. */
int split(unsigned x) {
    int lo = 0, hi = 0;
    while (1) {
        if (x == 0)
            break;
        if (x & 1)
            lo++;
        else
            hi++;
        x >>= 1;
    }
    return lo * 100 + hi;
}

/* Negative constants and unsigned comparisons. */
int signs(int x, unsigned y) {
    int r = -7;
    if (y > 0xfffffff0u)
        r = r - x;
    if (x <= -3)
        r = r * 2;
    return r;
}

void nothing(int x) {
    if (x)
        return;
}

int checked(int x) {
    if (x > 100)
        __builtin_unreachable();
    return x + 1;
}

int assumed(int x) {
    __builtin_assume(x < 10);
    return x * 2;
}

#ifdef TEST_MAIN
#include <stdio.h>

#define B(x) ((unsigned)(x))
#define G1(f, a) printf("#guard run («" #f "».low ctx %u#32) == some %u#32\n", B(a), B(f(a)))
#define G2(f, a, b)                                                            \
    printf("#guard run («" #f "».low ctx %u#32 %u#32) == some %u#32\n", B(a), \
           B(b), B(f(a, b)))
#define G3(f, a, b, c)                                                         \
    printf("#guard run («" #f "».low ctx %u#32 %u#32 %u#32) == some %u#32\n", \
           B(a), B(b), B(c), B(f(a, b, c)))

int main(void) {
    printf("import SpoleanTest.Gen.Low\n\n");
    printf("namespace SpoleanTest.Gen.Guards\n");
    printf("open Spolean SpoleanTest.Gen.Low\n\n");
    printf("def ctx : Ctx := ⟨.empty, fun _ s => s⟩\n");
    printf("def run (x : M ctx α) : Option α := (x ⟨(), 0⟩).map (·.1)\n\n");
    G1(count_down, 0);
    G1(count_down, 5);
    G1(count_down, -5);
    G2(gcd, 12, 18);
    G2(gcd, 7, 0);
    G2(gcd, 0, 9);
    G3(clamp, 5, 0, 3);
    G3(clamp, -5, 0, 3);
    G3(clamp, 2, 0, 3);
    G1(find_first, 8);
    G1(find_first, 0);
    G1(find_first, 0x80000000u);
    G1(sum_upto, 0);
    G1(sum_upto, 4);
    G1(split, 0);
    G1(split, 0xf0f0);
    G2(signs, 1, 0xffffffffu);
    G2(signs, -3, 0xffffffffu);
    G2(signs, -10, 3);
    G1(checked, 41);
    G1(assumed, 3);
    printf("#guard run («narrow».low ctx %u#8 %u#16) == some %u#32\n",
           (unsigned char)-9, 300u, B(narrow(-9, 300)));
    printf("#guard run («narrow».low ctx %u#8 %u#16) == some %u#32\n", 9u,
           65535u, B(narrow(9, 65535)));
    printf("#guard run («nothing».low ctx 0#32) == some ()\n");
    printf("-- Undefined in C, so the low spec has no result.\n");
    printf("#guard run («checked».low ctx 101#32) == none\n");
    printf("#guard run («assumed».low ctx 20#32) == none\n");
    printf("\nend SpoleanTest.Gen.Guards\n");
    return 0;
}
#endif
