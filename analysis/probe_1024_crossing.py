"""Exact mixed crossing jets and Bernstein certificates at sigma=0.5181489."""

from math import comb, factorial

import sympy as s

Y, J, t, w = s.symbols("Y J t w")
SIGMA = s.Rational(5181489, 10**7)
CUT = s.Rational(46, 25)
LOWER = s.Rational(7071, 5000)
COEFFICIENTS = [-46446, -145197, 455844, 44225, -222754, -112231, 0, 26206, 0, 117978]


def jets():
    # h'(x)=1/((1+x)sqrt(1-x)); log(rho((1+x)/2)/rho(1/2))=sqrt(2)*h.
    A, B = s.symbols("A B")
    h = s.series(1 / ((1 + t) * s.sqrt(1 - t)), t, 0, 7).removeO()
    f = [s.Integer(1)]
    for n in range(1, 8):
        f.append(
            s.expand(
                sum(
                    f[n - i - 1] * (A * h.coeff(t, i) - SIGMA * (-1) ** i)
                    for i in range(n)
                )
                / n
            )
        )
    # B=sqrt(2)*magnetic frequency in the angular Legendre factor.
    legendre = sum(
        s.prod(J - i * (i + 1) for i in range(k))
        * ((s.cosh(t) - 1) / 2) ** k
        / factorial(k) ** 2
        for k in range(4)
    )
    moments = s.series(legendre, t, 0, 8).removeO().expand()
    result = []
    for n in (1, 3, 5, 7):
        for k in range(n // 2 + 1):
            fxy = s.Poly(f[k].subs(A, (Y + B) / 2) * f[n - k].subs(A, (Y - B) / 2), B)
            result.append(
                s.expand(
                    sum(
                        c * 2 ** (i // 2) * factorial(i) * moments.coeff(t, i)
                        for (i,), c in fxy.terms()
                        if i % 2 == 0
                    )
                )
            )
    return result


def certificates():
    F = s.expand(sum(a * b for a, b in zip(COEFFICIENTS, jets())))
    assert F.subs({Y: 0, J: 0}) > 0 and LOWER**2 < 2
    compact = [
        s.cancel(t**7 * F.subs({Y: LOWER * CUT / t, J: 0})),
        s.cancel(
            (t * w) ** 7 * F.subs({Y: 3 * LOWER / (t * w), J: 3 * (3 - w) / w**2})
        ),
    ]
    data = []
    for spin, expr in enumerate(compact):
        poly = s.Poly(expr, t, w)
        scale = s.ilcm(*[v.q for v in poly.coeffs()])
        poly = poly.mul_ground(scale)
        charts = []
        for a in (0, 1):
            for b in range(1 + spin):
                # On this half box use coordinates x=2t-a and y=2w-b.
                local = s.Poly(
                    poly.as_expr().subs({t: (t + a) / 2, w: (w + b) / 2}), t, w
                )
                degree = 7 * spin
                net = [
                    [
                        sum(
                            c
                            * s.Rational(comb(i, k), comb(7, k))
                            * s.Rational(comb(j, m), comb(degree, m))
                            for (k, m), c in local.terms()
                            if k <= i and m <= j
                        )
                        * comb(7, i)
                        * comb(degree, j)
                        for j in range(degree + 1)
                    ]
                    for i in range(8)
                ]
                assert min(map(min, net)) > 0
                den = s.ilcm(*[v.q for row in net for v in row])
                charts.append((a, b, den, [[int(v * den) for v in row] for row in net]))
        data.append((poly, scale, charts))
    return F, data


def lean_source(data):
    code = """import Init

namespace AstraIsing1024
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

-- Homogeneous polynomial with nonnegative coefficients.
def bern (x y : R) : List R → R
  | [] => 0
  | c::cs => c*y^cs.length + x*bern x y cs

theorem bernPos (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (cs : List R)
    (hc : ∀ c ∈ cs, 0 ≤ c) : 0 ≤ bern x y cs := by
  induction cs with
  | nil => simp [bern]
  | cons c cs ih =>
    have hp : ∀ n : Nat, 0 ≤ y^n := by
      intro n
      induction n with
      | zero => grind
      | succ n hn => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg hn hy
    have h1 := OrderedRing.mul_nonneg (hc c (by simp)) (hp cs.length)
    have h2 := OrderedRing.mul_nonneg hx (ih (fun v h => hc v (by simp [h])))
    change 0 ≤ c*y^cs.length + x*bern x y cs
    grind

"""
    for spin, (poly, scale, charts) in enumerate(data):
        name = ["scalar", "spin"][spin]
        expr = str(poly.as_expr()).replace("**", "^")
        code += (
            f"def {name} (t : R) "
            + ("(w : R) " if spin else "")
            + f": R :=\n  {expr}\n\n"
        )
        for a, b, den, net in charts:
            tag = f"{name}{a}{b}"
            rows = [f"bern y (1-y) {row}" if spin else str(row[0]) for row in net]
            pars = "(x y : R)" if spin else "(x : R)"
            code += (
                f"def {tag} {pars} : R :=\n  bern x (1-x) [\n    "
                + ",\n    ".join(rows)
                + "]\n\n"
            )
            args = " x y" if spin else " x"
            code += (
                f"theorem {tag}Pos {pars} (hx : 0 ≤ x) (hx1 : x ≤ 1) "
                + ("(hy : 0 ≤ y) (hy1 : y ≤ 1) " if spin else "")
                + f": 0 ≤ {tag}{args} := by\n"
            )
            code += (
                f"  unfold {tag}\n  apply bernPos _ _ hx (by grind)\n  intro c hc\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc\n  rcases hc with "
                + " | ".join(["rfl"] * 8)
                + "\n"
            )
            if spin:
                code += (
                    "  all_goals\n    apply bernPos _ _ hy (by grind)\n    intro v hv\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv\n    rcases hv with "
                    + " | ".join(["rfl"] * 8)
                    + " <;> grind\n\n"
                )
            else:
                code += "  all_goals grind\n\n"
            # Verify identity as polynomial on ORIGINAL coordinates. No division.
            code += (
                f"set_option maxHeartbeats 5000000 in\nomit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in\ntheorem {tag}Identity (t : R) "
                + ("(w : R) " if spin else "")
                + f":\n    {den}*{name} t "
                + ("w " if spin else "")
                + f"= {tag} (2*t-{a}) "
                + (f"(2*w-{b})" if spin else "")
                + f" := by\n  simp only [{name}, {tag}, bern, List.length_cons, List.length_nil]\n  grind only\n\n"
            )
        code += (
            f"theorem {name}Positive (t : R) "
            + ("(w : R) " if spin else "")
            + "(ht : 0 ≤ t) (ht1 : t ≤ 1) "
            + ("(hw : 0 ≤ w) (hw1 : w ≤ 1) " if spin else "")
            + f": 0 ≤ {name} t "
            + ("w " if spin else "")
            + ":= by\n  by_cases h : 2*t ≤ 1\n"
        )
        for a in (0, 1):
            code += "  · "
            if spin:
                code += "by_cases k : 2*w ≤ 1\n"
            for b in range(1 + spin):
                prefix = "    · " if spin else ""
                indent = "      " if spin else "    "
                tag = f"{name}{a}{b}"
                code += (
                    prefix
                    + f"have hp := {tag}Pos (2*t-{a}) "
                    + (f"(2*w-{b}) " if spin else "")
                    + "(by grind) (by grind) "
                    + ("(by grind) (by grind)" if spin else "")
                    + f"\n{indent}rw [← {tag}Identity] at hp\n{indent}grind\n"
                )
    return code


def homogeneous_source(F, data):
    u, v, a, b = s.symbols("u v a b")
    raw = s.Poly(F.subs({Y: LOWER * u, J: v}), u, v)
    D = s.ilcm(*[c.q for c in raw.coeffs()])
    raw = raw.mul_ground(D)
    hom = sum(
        c * a**i * b**k * t ** (7 - i) * w ** (7 - i - 2 * k)
        for (i, k), c in raw.terms()
    )

    def expr(p):
        return str(p).replace("**", "^")

    omit = "omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in"
    cs, ct = data[0][1], data[1][1]
    return f"""
def raw (u v : R) : R := {expr(raw.as_expr())}

def hom (a b t w : R) : R := {expr(hom)}

{omit}
theorem homogenize (u v t w : R) : hom (u*t*w) (v*w^2) t w =
    (t*w)^7 * raw u v := by unfold hom raw; grind only

{omit}
theorem scalarClear (t : R) : {cs} * hom 46 0 (25*t) 1 = {D * 25**7} * scalar t := by
  unfold hom scalar
  grind only

{omit}
theorem spinClear (t w : R) : {ct} * hom 3 (3*(3-w)) t w = {D} * spin t w := by
  unfold hom spin
  grind only

theorem identityPositive : 0 < raw (0:R) 0 := by unfold raw; grind

theorem positivePower (x : R) (hx : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero => grind
  | succ _ ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih hx

theorem rawScalar (u t : R) (ht : 0 < t) (ht1 : t ≤ 1) (eq : 25*t*u=46) :
    0 ≤ raw u 0 := by
  have hh := homogenize u 0 (25*t) 1
  have ea : u*(25*t)*1=46 := by grind
  have eb : (0:R)*1^2=0 := by grind
  rw [ea, eb] at hh
  have ec := scalarClear t
  rw [hh] at ec
  have hp := scalarPositive t (by grind) ht1
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos (positivePower ((25:R)*t*1) (by grind) 7)
    (show 0 < -raw u 0 by grind)
  grind

theorem rawSpin (u j t w : R) (ht : 0 < t) (ht1 : t ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1)
    (et : t*u=j+1) (ew : w*(j+1)=3) : 0 ≤ raw u (j*(j+1)) := by
  have hh := homogenize u (j*(j+1)) t w
  have ea : u*t*w=3 := by grind
  have eb : j*(j+1)*w^2=3*(3-w) := by
    have h1 : j*w=3-w := by grind
    calc
      _ = (j*w)*(w*(j+1)) := by grind only
      _ = _ := by rw [h1,ew]; grind
  rw [ea, eb] at hh
  have ec := spinClear t w
  rw [hh] at ec
  have hp := spinPositive t w (by grind) ht1 (by grind) hw1
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos (positivePower (t*w) (OrderedRing.mul_pos ht hw) 7)
    (show 0 < -raw u (j*(j+1)) by grind)
  grind

"""
