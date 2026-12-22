/* Functions that use memory, for the low specs. Compiled natively with
 * -DTEST_MAIN, this file prints Lean #guard lines that compare the low specs
 * with the results of the compiled C code. Every scenario sets the globals it
 * reads, so the order of the calls does not matter. */

#include <stddef.h>

struct node {
    int val;
    struct node *next;
};

struct fifo {
    struct node *head;
    struct node *tail;
    unsigned count;
};

int g_counter;
int g_table[8] = {3, 1, 4, 1, 5, 9, 2, 6};
const int g_const[2] = {7, 8};
struct fifo g_q;
struct node g_nodes[4];

int get(int *p) { return *p; }

void set(int *p, int v) { *p = v; }

void swap(int *a, int *b) {
    int t = *a;
    *a = *b;
    *b = t;
}

int bump(void) {
    g_counter = g_counter + 1;
    return g_counter;
}

void fifo_init(struct fifo *q) {
    q->head = NULL;
    q->tail = NULL;
    q->count = 0;
}

void fifo_push(struct fifo *q, struct node *n) {
    n->next = NULL;
    if (q->tail == NULL)
        q->head = n;
    else
        q->tail->next = n;
    q->tail = n;
    q->count = q->count + 1;
}

struct node *fifo_pop(struct fifo *q) {
    struct node *n = q->head;
    if (n == NULL)
        return NULL;
    q->head = n->next;
    if (q->head == NULL)
        q->tail = NULL;
    q->count = q->count - 1;
    return n;
}

int fifo_is_empty(struct fifo *q) { return q->head == NULL; }

/* Scenarios: no pointer parameters. */

int s_swap(int a, int b) {
    swap(&a, &b);
    return a - b;
}

int s_set_get(int v) {
    int x;
    set(&x, v);
    return get(&x) + get(&g_table[2]);
}

int s_bump(int k) {
    g_counter = 0;
    while (k > 0) {
        bump();
        k = k - 1;
    }
    return g_counter;
}

int s_sum_table(int n) {
    int s = 0;
    for (int i = 0; i < n && i < 8; i++)
        s = s + g_table[i];
    return s;
}

int s_local_array(int n) {
    int a[4];
    for (int i = 0; i < 4; i++)
        a[i] = i * n;
    return a[0] + a[1] + a[2] + a[3];
}

int s_const(int i) { return g_const[i & 1]; }

int s_fifo(int k) {
    fifo_init(&g_q);
    for (int i = 0; i < 4; i++) {
        g_nodes[i].val = i + k;
        fifo_push(&g_q, &g_nodes[i]);
    }
    int s = 0;
    for (int i = 0; i < 3; i++)
        s = s * 10 + fifo_pop(&g_q)->val;
    return s * 10 + (int)g_q.count + fifo_is_empty(&g_q);
}

int s_fifo_empty(void) {
    fifo_init(&g_q);
    int a = fifo_is_empty(&g_q);
    fifo_push(&g_q, &g_nodes[0]);
    int b = fifo_is_empty(&g_q);
    fifo_pop(&g_q);
    return a * 100 + b * 10 + fifo_is_empty(&g_q) + (fifo_pop(&g_q) == NULL);
}

/* A large constant and a global array with a variable index. */
static const unsigned char g_debruijn[32] = {
    0,  1,  28, 2,  29, 14, 24, 3, 30, 22, 20, 15, 25, 17, 4,  8,
    31, 27, 13, 23, 21, 19, 16, 7, 26, 12, 18, 6,  11, 5,  10, 9};

int s_ctz(unsigned x) {
    if (x == 0)
        return 32;
    return g_debruijn[((x & -x) * 0x077CB531u) >> 27];
}

/* select of pointers. */
int s_pick(int c) {
    int *p = c > 0 ? &g_table[1] : &g_table[2];
    return *p;
}

#ifdef TEST_MAIN
#include <stdio.h>

#define B(x) ((unsigned)(x))
#define G0(f) printf("#guard run («" #f "».low ctx) == some %u#32\n", B(f()))
#define G1(f, a) printf("#guard run («" #f "».low ctx %u#32) == some %u#32\n", B(a), B(f(a)))
#define G2(f, a, b)                                                            \
    printf("#guard run («" #f "».low ctx %u#32 %u#32) == some %u#32\n", B(a), \
           B(b), B(f(a, b)))

int main(void) {
    printf("import SpoleanTest.Gen.LowMem.Low\n\n");
    printf("namespace SpoleanTest.Gen.LowMem.Guards\n");
    printf("open Spolean SpoleanTest.Gen.LowMem.Code SpoleanTest.Gen.LowMem.Low\n\n");
    printf("def ctx : Ctx := ⟨.empty, fun _ s => s⟩\n");
    printf("def run (x : M ctx α) : Option α := (x { mem := program.initMem }).map (·.1)\n\n");
    G2(s_swap, 3, 10);
    G2(s_swap, -5, 7);
    G1(s_set_get, 42);
    G1(s_set_get, -1);
    G1(s_bump, 0);
    G1(s_bump, 5);
    G1(s_sum_table, 0);
    G1(s_sum_table, 3);
    G1(s_sum_table, 8);
    G1(s_sum_table, 100);
    G1(s_local_array, 0);
    G1(s_local_array, 7);
    G1(s_local_array, -3);
    G1(s_const, 0);
    G1(s_const, 5);
    G1(s_fifo, 0);
    G1(s_fifo, 2);
    G0(s_fifo_empty);
    G1(s_ctz, 0);
    G1(s_ctz, 1);
    G1(s_ctz, 40);
    G1(s_ctz, 0x80000000u);
    G1(s_pick, 1);
    G1(s_pick, -1);
    return 0;
}
#endif
