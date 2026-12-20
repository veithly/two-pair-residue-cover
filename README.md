# two-pair-residue-cover

Dependency-free CommonJS for exact maximum congruence-class coverage at four moduli in a uniform complete period. The normalized moduli may share factors within the two given pairs, but must be coprime across pairs. The solver constructs an optimal compact phase plan without scanning the period or phase budgets. No file, network, or process operations.

```js
const { maxTwoPairCoverage, expandTwoPairWitness } = require('two-pair-residue-cover');
const answer = maxTwoPairCoverage([2, 4, 3, 9], [1, 1, 1, 1]);
// answer.covered === 31n in answer.M === 36n.
const phases = expandTwoPairWitness(answer);
// The phase pairs are [modulus, residue] BigInts.
```

## API

`maxTwoPairCoverage(moduli, budgets, options?)` takes distinct positive moduli `[a,b,c,d]` paired as `(a,b)` and `(c,d)`, plus four nonnegative budgets. All integers can be BigInt or safe integer Number. With common gcd `g`, write `a=g*h*A`, `b=g*h*B`, `c=g*k*C`, `d=g*k*D`, where `A,B` are coprime, `C,D` are coprime, and `h*A*B` and `k*C*D` are coprime. Either pair factor may be 1. Equal requests for the same modulus must be merged outside this four-distinct-modulus API.

Set `period` to a positive multiple of the least period `M=g*h*k*A*B*C*D` to scale the answer, or omit it to use `M`. The return value includes `covered`, `coveredInLeastPeriod`, the least period `M`, and the compact constructive `plan`.

- `mode: 'atMost'` (default) treats each budget as an upper bound.
- `mode: 'exact'` fills each count. With default `distinct: true`, an exact quota above the modulus is infeasible. With `distinct: false`, repeat phases to fill surplus quotas. Repeats add no coverage. Local distinctness does not forbid overlap between different phase families.
- `expandTwoPairWitness(result, maxOutput?)` reconstructs explicit phase pairs from the result's original problem data. The default output cap is 100,000 pairs. It revalidates input and does not trust a user-modified compact plan as loop bounds.

## Exact solver

In each outer class modulo `g`, the first pair acts on `h` inner grids with dimensions `A` and `B`; the second acts on `k` inner grids with dimensions `C` and `D`. The two sides are independent coordinates before selection. Holding other families fixed, each can optimally be packed into whole inner blocks and at most one partial. If the full-block counts of the two sides are `F1` and `F2`, full coverage is possible exactly when `floor(F1/h)+floor(F2/k) >= g`.

Otherwise at most four outer classes contain partial blocks. The solver enumerates their outer equality patterns and feasible within-side sharing. For a fixed pattern, at most one marked aggregate count per side can be strictly inside its bounds; that count is determined by the remaining demand modulo the side's width. Unmarked classes have identical capacities, and opposite packing gives their exact optimum. At most 15 outer partitions, four within-side sharing choices, and 80 marked configurations per side are needed. BigInt costs depend on input bit length, but the arithmetic case count does not grow with the period or budgets.

Compact plans store cyclic full-block runs for complete coverage, or marked blocks plus opposite anonymous runs otherwise. A side of width `w` maps inner index `p` in outer class `j` to phases `j+g*p+g*w*x`. Explicit expansion visits only occupied blocks. The theorem is for uniform complete periods, not arbitrary weights or other overlap patterns.

The included `node:test` suite compares against independent literal phase-subset unions and unrestricted occupancy enumerations, checks constructive witness counts, and includes large BigInt and exact/repeated-quota fixtures. No external packages.

MIT licensed.
