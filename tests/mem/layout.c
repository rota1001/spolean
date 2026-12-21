// Structs to check the layout in Memory.lean against clang. The sizes come
// from the data layout of LLVM, the offsets from the debug information.

struct pad {
    char a;
    int b;
    short c;
};
struct wide {
    char a;
    long long b;
    char c;
};
struct small {
    short a;
    char b;
};
struct ptrs {
    char a;
    void *p;
    char b;
};
struct nested {
    struct pad x;
    char y;
    struct wide z;
};
struct arrays {
    char a[3];
    int b;
    short c[3];
};

struct pad g_pad = {1, -2, 3};
struct wide g_wide = {1, 2, 3};
struct small g_small = {1, 2};
struct ptrs g_ptrs = {1, &g_pad, 2};
struct nested g_nested = {{1, 2, 3}, 4, {5, 6, 7}};
struct arrays g_arrays = {{1, 2, 3}, 4, {5, 6, 7}};
struct pad g_pads[3];
const int g_table[4] = {1, 2, 3, 4};
const int *g_ref = &g_table[2];
