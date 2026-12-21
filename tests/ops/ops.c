// One function per operation. Compiled to the host, main prints #guard lines
// that check the low specs against the results of the C code.

unsigned add(unsigned a, unsigned b) { return a + b; }
unsigned sub(unsigned a, unsigned b) { return a - b; }
unsigned mul(unsigned a, unsigned b) { return a * b; }
unsigned udiv(unsigned a, unsigned b) { return a / b; }
unsigned urem(unsigned a, unsigned b) { return a % b; }
unsigned shl(unsigned a, unsigned b) { return a << b; }
unsigned lshr(unsigned a, unsigned b) { return a >> b; }
unsigned band(unsigned a, unsigned b) { return a & b; }
unsigned bor(unsigned a, unsigned b) { return a | b; }
unsigned bxor(unsigned a, unsigned b) { return a ^ b; }

int sadd(int a, int b) { return a + b; }
int ssub(int a, int b) { return a - b; }
int smul(int a, int b) { return a * b; }
int sdiv(int a, int b) { return a / b; }
int srem(int a, int b) { return a % b; }
int ashr(int a, int b) { return a >> b; }

int eq(unsigned a, unsigned b) { return a == b; }
int ne(unsigned a, unsigned b) { return a != b; }
int ult(unsigned a, unsigned b) { return a < b; }
int ule(unsigned a, unsigned b) { return a <= b; }
int ugt(unsigned a, unsigned b) { return a > b; }
int uge(unsigned a, unsigned b) { return a >= b; }
int slt(int a, int b) { return a < b; }
int sle(int a, int b) { return a <= b; }
int sgt(int a, int b) { return a > b; }
int sge(int a, int b) { return a >= b; }

unsigned zext8(unsigned a) { return (unsigned char)a; }
int sext8(unsigned a) { return (signed char)a; }
unsigned zext16(unsigned a) { return (unsigned short)a; }
int sext16(unsigned a) { return (short)a; }

#ifdef TEST_MAIN
#include <limits.h>
#include <stdio.h>

static const unsigned V[] = {0,          1,          2,          7,
                             31,         32,         0x7f,       0x80,
                             0xff,       0x8000,     0x7fffffff, 0x80000000,
                             0xfffffffe, 0xffffffff};
#define N (sizeof V / sizeof V[0])

// The low spec has no result where C is undefined.
#define G2(f, undefined)                                                       \
    for (unsigned i = 0; i < N; i++)                                           \
        for (unsigned j = 0; j < N; j++) {                                     \
            unsigned a = V[i], b = V[j];                                       \
            int sa = (int)a, sb = (int)b, r;                                   \
            (void)sa, (void)sb, (void)r;                                       \
            printf("#guard run («" #f "».low ctx %u#32 %u#32) == ", a, b);     \
            if (undefined)                                                     \
                printf("none\n");                                              \
            else                                                               \
                printf("some %u#32\n", (unsigned)f(a, b));                     \
        }

#define G1(f)                                                                  \
    for (unsigned i = 0; i < N; i++)                                           \
        printf("#guard run («" #f "».low ctx %u#32) == some %u#32\n", V[i],    \
               (unsigned)f(V[i]));

int main(void) {
    printf("import SpoleanTest.Gen.Ops.Low\n\n");
    printf("namespace SpoleanTest.Gen.Ops.Guards\n");
    printf("open Spolean SpoleanTest.Gen.Ops.Low\n\n");
    printf("def ctx : Ctx := ⟨.empty, fun _ s => s⟩\n");
    printf("def run (x : M ctx α) : Option α := (x default).map (·.1)\n\n");
    G2(add, 0);
    G2(sub, 0);
    G2(mul, 0);
    G2(udiv, b == 0);
    G2(urem, b == 0);
    G2(shl, b >= 32);
    G2(lshr, b >= 32);
    G2(band, 0);
    G2(bor, 0);
    G2(bxor, 0);
    G2(sadd, __builtin_add_overflow(sa, sb, &r));
    G2(ssub, __builtin_sub_overflow(sa, sb, &r));
    G2(smul, __builtin_mul_overflow(sa, sb, &r));
    G2(sdiv, sb == 0 || (sa == INT_MIN && sb == -1));
    G2(srem, sb == 0 || (sa == INT_MIN && sb == -1));
    G2(ashr, b >= 32);
    G2(eq, 0);
    G2(ne, 0);
    G2(ult, 0);
    G2(ule, 0);
    G2(ugt, 0);
    G2(uge, 0);
    G2(slt, 0);
    G2(sle, 0);
    G2(sgt, 0);
    G2(sge, 0);
    G1(zext8);
    G1(sext8);
    G1(zext16);
    G1(sext16);
    printf("\nend SpoleanTest.Gen.Ops.Guards\n");
    return 0;
}
#endif
