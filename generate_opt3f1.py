
import sympy as s
from math import comb
from pathlib import Path

p, q, r, d, e, f = s.symbols(
    "p q r d e f", real=True
)

H = s.Matrix([
    [0, p, 0, 0],
    [p, d, q, 0],
    [0, q, e, r],
    [0, 0, r, f]
])

# Exact state recursion.
S = [s.Matrix([1, 0, 0, 0])]

for k in range(9):
    S.append(
        (H * S[-1]).applyfunc(s.expand)
    )

# Exact probability derivatives.
def P(j, k):
    return s.expand(sum(
        comb(k, l)
        * [1, 0, -1, 0][(k - 2*l) % 4]
        * S[l][j]
        * S[k-l][j]
        for l in range(k+1)
    ))

K = [
    s.expand(sum(
        j * P(j, k)
        for j in range(4)
    ))
    for k in range(10)
]

M = [
    s.expand(sum(
        j*j * P(j, k)
        for j in range(4)
    ))
    for k in range(9)
]

V = [
    s.expand(
        M[k] - sum(
            comb(k, l) * K[l] * K[k-l]
            for l in range(k+1)
        )
    )
    for k in range(9)
]

F = [
    s.expand(
        4*p*p*V[k] - sum(
            comb(k, l)
            * K[l+1]
            * K[k-l+1]
            for l in range(k+1)
        )
    )
    for k in range(9)
]

# Results are calculated, not supplied.
for k in range(9):
    print(
        "DEFICIT_ORDER", k,
        s.factor(F[k].subs({d: 0, e: 0})),
        flush=True
    )

print("VARIANCE_SECOND:", V[2], flush=True)

def lean(x):
    return str(s.expand(x)).replace("**", "^")

L = [
    "import P85_4opt3e_RealPhysicalDeficitJets",
    "",
    "namespace Lanzarini",
    "",
    "set_option maxHeartbeats 12000000",
    "set_option maxRecDepth 4096",
    "",
    "open scoped BigOperators"
]

N = []
a = "p q r d e f"

def th(name, statement, proof):
    N.append(name)
    L.extend([
        "",
        f"theorem {name} (p q r d e f : ℝ) :",
        "  " + statement + " := by",
        *["  " + x for x in proof]
    ])

# Stage A: cached state identities.
for k in range(10):
    vector = ", ".join(map(lean, S[k]))

    statement = (
        f"p85_opt3b_realState {a} {k}"
        f" = ![{vector}]"
    )

    proof = ["rfl"] if k == 0 else [
        f"rw [p85_opt3b_real_succ, f1_state_{k-1}]",
        "funext j",
        "fin_cases j <;> simp [p85_opt3b_realStep] <;> ring"
    ]

    th(f"f1_state_{k}", statement, proof)

# Stage B: exact probability identities.
for k in range(10):

    states = ", ".join(
        f"f1_state_{i}"
        for i in range(k+1)
    )

    for j in range(1, 4):

        th(
            f"f1_prob_{j}_{k}",
            f"p85_opt3c_probability {a} {j} {k}"
            f" = {lean(P(j, k))}",
            [
                "simp only [p85_opt3c_probability, "
                "Finset.sum_range_succ, "
                "Finset.sum_range_zero, "
                "Nat.reduceAdd, Nat.reduceSub]",

                "norm_num [p85_opt3c_phase, "
                + states +
                ", pow_succ, Complex.I_mul_I, "
                "Complex.mul_re, Complex.mul_im, "
                "Complex.star_def, Complex.add_re, "
                "Complex.add_im, Complex.neg_re, "
                "Complex.neg_im] <;> ring"
            ]
        )

    # Stage C: moment identities.
    for name, vals in [("K", K), ("M2", M)]:

        if k >= len(vals):
            continue

        probs = ", ".join(
            f"f1_prob_{j}_{k}"
            for j in range(1, 4)
        )

        th(
            f"f1_{name}_{k}",
            f"p85_opt3d_{name} {a} {k}"
            f" = {lean(vals[k])}",
            [
                f"rw [p85_opt3d_{name}_explicit, "
                + probs + "] <;> ring"
            ]
        )

# Stage D: variance and physical deficit.
delta = s.Symbol("delta", real=True)

for k in range(9):

    moments = ", ".join(
        [f"f1_M2_{k}"]
        + [
            f"f1_K_{i}"
            for i in range(k+1)
        ]
    )

    th(
        f"f1_V_{k}",
        f"p85_opt3e_V {a} {k}"
        f" = {lean(V[k])}",
        [
            "simp only [p85_opt3e_V, "
            "p85_opt3e_pair, Nat.reduceAdd, "
            + moments + "] <;> ring"
        ]
    )

    name = f"f1_F_base_{k}"
    N.append(name)

    result = lean(
        F[k].subs({
            d: 0,
            e: 0,
            f: delta
        })
    )

    cached = ", ".join(
        [f"f1_V_{k}"]
        + [
            f"f1_K_{i}"
            for i in range(k+2)
        ]
    )

    L.extend([
        "",
        f"theorem {name} (p q r delta : ℝ) :",
        f"  iteratedDeriv {k}",
        "    (p84_4c2_D p q r 0 0 delta) 0",
        f"    = {result} := by",
        "  rw [p85_opt3e_physical_F]",
        "  simp only [p85_opt3e_F, "
        "p85_opt3e_pair, p85_opt3e_J, "
        "Nat.reduceAdd, "
        + cached + "] <;> ring"
    ])

# Stage E: physical variance.
L.extend([
    "",
    "theorem f1_variance_second "
    "(p q r d e f : ℝ) :",
    "  iteratedDeriv 2",
    "    (p84_4c1_V p q r d e f) 0",
    "    = 2*p^2 := by",
    "  rw [p85_opt3e_physical_V, f1_V_2]"
])

# The DOI expression is a theorem target,
# never an input to the evaluator.
L.extend([
    "",
    "theorem f1_eighth_coefficient "
    "(p q r delta : ℝ) :",
    "  iteratedDeriv 8",
    "    (p84_4c2_D p q r 0 0 delta) 0 /",
    "    (Nat.factorial 8 : ℝ) =",
    "    p^4*q^2 *",
    "      (4*(r^2-3*q^2+3*p^2)^2",
    "       + r^2*delta^2)/144 := by",
    "  rw [f1_F_base_8]",
    "  norm_num [Nat.factorial] <;> ring"
])

N.extend([
    "f1_variance_second",
    "f1_eighth_coefficient"
])

L.append("")

for name in N:
    L.append("#print axioms " + name)

L.append("")
L.append("end Lanzarini")

target = Path(
    "P85_4opt3f1_IncrementalExactPolynomialEvaluation.lean"
)

target.write_text(
    "\n".join(L) + "\n",
    encoding="utf8"
)

Path("opt3f1-theorems.txt").write_text(
    "\n".join(N) + "\n",
    encoding="utf8"
)

print("GENERATED_THEOREMS:", len(N))
print("GENERATED_SOURCE:", target)
