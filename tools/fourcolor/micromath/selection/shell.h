/* Each spoke supplies three candidate positions. A five on the rim
   excludes its second exterior position. Count present fives with a
   unary threshold vector, without assuming the two-per-spoke bound. */
enum { MAX_SPOKES = 7, WIDTH = 3*MAX_SPOKES+1 };
typedef struct { Symbol one, two, three, outside; } Spoke;

static Spoke spoke(Symbol six, Symbol a, Symbol b) {
    Symbol x = neg(six), y = a, z = both(six,b);
    Symbol one = either(x,either(y,z));
    Symbol two = either(both(x,y),both(z,either(x,y)));
    Symbol three = both(x,both(y,z));
    return (Spoke){one,two,three,both(a,implies(six,b))};
}

/* The four arguments ask for at least j, j-1, j-2 and j-3 on the
   preceding spokes. Thresholds at or below zero always hold. */
static Symbol more(Spoke s, Symbol u, Symbol v, Symbol w, Symbol t) {
    return either(either(u,both(v,s.one)),either(both(w,s.two),both(t,s.three)));
}

static void advance(Symbol *q, Spoke s, unsigned i) {
    for (unsigned j = 3*i; j; --j)
        q[j] = more(s,q[j],q[j-1],q[j >= 2 ? j-2 : 0],q[j >= 3 ? j-3 : 0]);
}
