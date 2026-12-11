import Init

namespace Astra1018

open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Twice-reflected crossing, with common positive normalization removed.
def functional (q : R) : R := q*(q-1)*(q-2)-7*q

theorem identitySign : functional (-1 : R) = 1 := by unfold functional; grind

theorem gapPolynomial (x : R) :
    functional (5+x) = (5+x)*(5+7*x+x*x) := by unfold functional; grind

section
variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem positiveTerm (x w : R) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    0 ≤ w * functional (5+x) := by
  rw [gapPolynomial]
  exact OrderedRing.mul_nonneg hw (OrderedRing.mul_nonneg (by grind)
    (by have := OrderedRing.mul_nonneg hx hx; grind))

def total (terms : List (R × R)) : R :=
  terms.foldr (fun (x,w) acc => w * functional (5+x) + acc) 0

theorem partialPositive (terms : List (R × R))
    (h : ∀ v ∈ terms, 0 ≤ v.1 ∧ 0 ≤ v.2) : 0 ≤ total terms := by
  induction terms with
  | nil => change (0 : R) ≤ 0; grind
  | cons a rest ih =>
    have ha := h a (by simp)
    have hr := ih (fun v hv => h v (by simp [hv]))
    change 0 ≤ a.2 * functional (5+a.1) + total rest
    have := positiveTerm a.1 a.2 ha.1 ha.2
    grind

-- A convergent zero crossing sum must eventually have residual < 1.
theorem exclusion (terms : List (R × R))
    (h : ∀ v ∈ terms, 0 ≤ v.1 ∧ 0 ≤ v.2)
    (crossing : functional (-1) + total terms < 1) : False := by
  rw [identitySign] at crossing
  have := partialPositive terms h
  grind

def moment (terms : List (R × R)) : R :=
  terms.foldr (fun (d,w) acc => w * functional (d-1) + acc) 0

-- d is the primary dimension plus a descendant level. The input is one
-- truncation of the convergent differentiated crossing equation.
theorem dimensionBound (terms : List (R × R))
    (weights : ∀ v ∈ terms, 0 ≤ v.2)
    (crossing : functional (-1 : R) + moment terms < 1) :
    ∃ v ∈ terms, v.1 < 6 := by
  apply Classical.byContradiction
  intro noSmall
  have lower : ∀ v ∈ terms, 0 ≤ v.1 - 6 := by
    intro v hv
    have h : ¬ v.1 < 6 := fun h => noSmall ⟨v,hv,h⟩
    grind
  have pos : 0 ≤ moment terms := by
    clear crossing noSmall
    induction terms with
    | nil => change (0 : R) ≤ 0; grind
    | cons a rest ih =>
      have ha := positiveTerm (a.1-6) a.2 (lower a (by simp)) (weights a (by simp))
      have he : 5+(a.1-6) = a.1-1 := by grind
      rw [he] at ha
      have hr := ih (fun v hv => weights v (by simp [hv])) (fun v hv => lower v (by simp [hv]))
      change 0 ≤ a.2 * functional (a.1-1) + moment rest
      grind
  rw [identitySign] at crossing
  grind

-- a=2 Δσ, b=8 sqrt(2) E. This is 512*240 times the functional
-- [x³] - ((a+1)(a+2)/6+1/240)[x] on a normalized radial monomial.
def radial (a b : R) : R :=
  5120*a^2*b-960*a*b^2+3840*a*b+512*a+40*b^3-480*b^2-704*b

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem radialShift (u x : R) :
    radial (1+u) (16*(1+u)+13+x) =
    5120*u^2+11968*u+4456+x*(5120*u^2+23680*u+25656+
      x*(960*u+2040+40*x)) := by unfold radial; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem radialJet (a b : R) : radial a b =
    40*((b-8*a)^3+12*(b-8*a)*(16*a-b)+16*(7*b-64*a))
    -(2560*(a+1)*(a+2)+64)*(b-8*a) := by unfold radial; grind

theorem rootLower (r : R) (hr : 0 ≤ r) (hs : r*r = 2) : 140 ≤ 99*r := by
  apply Classical.byContradiction
  intro h
  have h1 : 0 ≤ 140-99*r := by grind
  have h2 : 0 ≤ 140+99*r := by grind
  have := OrderedRing.mul_nonneg h1 h2
  grind

theorem radialNonneg (a b : R) (ha : 1 ≤ a) (hb : 16*a+13 ≤ b) : 0 ≤ radial a b := by
  let u := a-1
  let x := b-(16*a+13)
  have hu : 0 ≤ u := by dsimp [u]; grind
  have hx : 0 ≤ x := by dsimp [x]; grind
  have hs : 0 ≤ u^2 := by have := OrderedRing.mul_nonneg hu hu; grind
  have e := radialShift u x
  have ea : 1+u = a := by dsimp [u]; grind
  rw [ea] at e
  have eb : 16*a+13+x = b := by dsimp [x]; grind
  rw [eb] at e
  rw [e]
  have h1 := OrderedRing.mul_nonneg hx (show 0 ≤ 960*u+2040+40*x by grind)
  have h2 := OrderedRing.mul_nonneg hx
    (show 0 ≤ 5120*u^2+23680*u+25656+x*(960*u+2040+40*x) by grind)
  grind

structure State (R : Type) where
  scalar : Bool
  dimension : R
  level : R
  weight : R

def radialSum (a root : R) (xs : List (State R)) : R :=
  xs.foldr (fun s v => s.weight * radial a (8*root*(s.dimension+s.level)) + v) 0

-- The radial expansion has nonnegative weights and levels. Even-spin
-- unitarity gives dimension ≥ 3 for every non-scalar primary in 3D.
theorem scalarBound (a root : R) (xs : List (State R))
    (ha : 1 ≤ a) (hi : 25*a ≤ 28) (hr0 : 0 ≤ root) (hsq : root*root = 2)
    (unitary : ∀ s ∈ xs, 0 ≤ s.weight ∧ 0 ≤ s.level ∧ 0 ≤ s.dimension ∧
      (s.scalar = false → 3 ≤ s.dimension))
    (crossing : radial a 0 + radialSum a root xs < 1) :
    ∃ s ∈ xs, s.scalar = true ∧ 1120*s.dimension < 99*(16*a+13) := by
  apply Classical.byContradiction
  intro h
  have hr := rootLower root hr0 hsq
  have each : ∀ s ∈ xs, 0 ≤ s.weight * radial a (8*root*(s.dimension+s.level)) := by
    intro s hs
    obtain ⟨hw, hn, hd, spin⟩ := unitary s hs
    have cut : 99*(16*a+13) ≤ 1120*s.dimension := by
      cases e : s.scalar with
      | false => have := spin e; grind
      | true =>
        have := fun (hh : 1120*s.dimension < 99*(16*a+13)) => h ⟨s,hs,e,hh⟩
        grind
    have hroot : 0 ≤ root := by grind
    have hdiff : 0 ≤ 99*root-140 := by grind
    have hdif := OrderedRing.mul_nonneg hdiff hd
    have hlev := OrderedRing.mul_nonneg hroot hn
    exact OrderedRing.mul_nonneg hw (radialNonneg a _ ha (by grind))
  have pos : 0 ≤ radialSum a root xs := by
    clear h crossing unitary
    induction xs with
    | nil => change (0:R) ≤ 0; grind
    | cons s xs ih =>
      have h1 := each s (by simp)
      have h2 := ih (fun v hv => each v (by simp [hv]))
      change 0 ≤ s.weight * radial a (8*root*(s.dimension+s.level)) + radialSum a root xs
      grind
  unfold radial at crossing
  grind


end

def euler (p a b x y : Int) : Int :=
  y^4-a*x*y^3+b*x^2*y^2-p^3*a*x^3*y+p^6*x^4

theorem reciprocity (p a b x y : Int) :
    euler p a b y (p^3*x) = p^6 * euler p a b x y := by
  unfold euler
  grind

-- The nonzero Fourier modes, grouped by c = u*v.  For each c the
-- inverse-phase orbit sums to the twisted Kloosterman factor.
def fsum (xs : List Nat) (f : Nat → R) : R := (xs.map f).foldr (· + ·) 0

private theorem fcongr (xs : List Nat) (f g : Nat → R) (h : ∀ x ∈ xs, f x = g x) :
    fsum xs f = fsum xs g := by
  unfold fsum
  rw [List.map_congr_left h]

private theorem permSum {xs ys : List Nat} (hp : xs.Perm ys) (f : Nat → R) :
    fsum xs f = fsum ys f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [fsum] at ih ⊢; rw [ih]
  | swap x y l => simp [fsum]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem sumAdd (xs : List Nat) (f g : Nat → R) :
    fsum xs (fun x => f x + g x) = fsum xs f + fsum xs g := by
  induction xs with
  | nil => simp [fsum]; grind
  | cons x xs ih => simp [fsum] at ih ⊢; grind

private theorem sumSwap (xs ys : List Nat) (f : Nat → Nat → R) :
    fsum xs (fun x => fsum ys (f x)) = fsum ys (fun y => fsum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [fsum] at ih ⊢; grind
  | cons x xs ih =>
    change fsum ys (f x) + _ = fsum ys (fun y => f x y + fsum xs (fun a => f a y))
    rw [sumAdd]
    exact congrArg (fun z => fsum ys (f x) + z) ih

private theorem factorSum (xs : List Nat) (f : Nat → R) (a : R) :
    fsum xs (fun u => f u * a) = fsum xs f * a := by
  induction xs with
  | nil => simp [fsum]; grind
  | cons x xs ih => simp [fsum] at ih ⊢; grind

def walk {S : Type} (units : List Nat) (step : Nat → S → S) (hit : S → R) :
    Nat → S → R
  | 0, s => hit s
  | m+1, s => fsum units (fun x => walk units step hit m (step x s))

-- Fourier inversion for the walk adding (x,1/x). Orthogonality is
-- given only for one state, before any steps or tuple enumeration.
theorem fourierWalk {S : Type} (units modes : List Nat) (step : Nat → S → S)
    (hit : S → R) (norm : R) (phase : Nat → S → R) (jump : Nat → Nat → R)
    (orth : ∀ s, hit s * norm = fsum modes (fun k => phase k s))
    (character : ∀ k ∈ modes, ∀ x ∈ units, ∀ s, phase k (step x s) = phase k s * jump k x)
    (m : Nat) (s : S) :
    walk units step hit m s * norm =
      fsum modes (fun k => phase k s * (fsum units (jump k))^m) := by
  induction m generalizing s with
  | zero =>
    rw [walk, orth]
    apply fcongr
    intro k _
    grind
  | succ m ih =>
    rw [walk, ← factorSum]
    calc
      _ = fsum units (fun x => fsum modes (fun k =>
          phase k (step x s) * (fsum units (jump k))^m)) := by
            apply fcongr
            intro x _
            exact ih _
      _ = _ := by
        rw [sumSwap]
        apply fcongr
        intro k hk
        calc
          _ = fsum units (fun x => jump k x * (phase k s * (fsum units (jump k))^m)) := by
            apply fcongr
            intro x hx
            rw [character k hk x hx]
            grind
          _ = _ := by rw [factorSum]; grind

-- For each u≠0, v=c/u permutes the units. Setting key(u,v)=uv
-- groups all nonzero frequencies under one multiplicative index c.
theorem groupedModes (units : List Nat) (phase : Nat → Nat → R)
    (key divide : Nat → Nat → Nat) (kl : Nat → R) (m : Nat)
    (perm : ∀ u ∈ units, (units.map (divide u)).Perm units)
    (cancel : ∀ u ∈ units, ∀ c ∈ units, key u (divide u c) = c) :
    fsum units (fun u => fsum units (fun v => phase u v * kl (key u v)^m)) =
    fsum units (fun c => fsum units (fun u => phase u (divide u c)) * kl c^m) := by
  calc
    _ = fsum units (fun u => fsum units (fun c => phase u (divide u c) * kl c^m)) := by
      apply fcongr
      intro u hu
      rw [← permSum (perm u hu) (fun v => phase u v * kl (key u v)^m)]
      unfold fsum
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro c hc
      simp [cancel u hu c hc]
    _ = _ := by
      rw [sumSwap]
      apply fcongr
      intro c _
      exact factorSum units _ _

-- A complete prime-five instance, including Fourier inversion and direct enumeration.
def units5 := [1,2,3,4]
def inv5 (x : Nat) := x^3 % 5
def kl5 (c : Nat) := ((units5.map (fun x => 357^((x+c*inv5 x)%5))).sum)%641
def direct5 (m s : Nat) := visit m 1 1 where
  visit : Nat → Nat → Nat → Nat
  | 0,a,b => if a*b%5 == s then 1 else 0
  | n+1,a,b => (units5.map (fun x => visit n (a+x) (b+inv5 x))).sum

def fourier5 (m s : Nat) :=
  (359 * (4^m + (if m%2==0 then 639 else 2) +
    (units5.map (fun c => (kl5 c)^m * kl5 (c*s%5))).sum))%641

def fourierAgreement : Bool := [4,5].all (fun m => units5.all (fun s =>
  fourier5 m s == direct5 (m-1) s))

def sampleValue : Nat := if fourierAgreement then 1 else 0

theorem fourierSample : sampleValue = 1 := by decide

def rationalRadial (a b : Rat) : Rat := radial a b

theorem certifiedRadial (a b : Rat) (ha : 1 ≤ a) (hb : 16*a+13 ≤ b) :
    0 ≤ rationalRadial a b := radialNonneg a b ha hb

def gapTest (x w : Rat) : Rat := w * functional (5+x)

theorem rationalGap (x w : Rat) (hx : 0 ≤ x) (hw : 0 ≤ w) : 0 ≤ gapTest x w :=
  positiveTerm x w hx hw

end Astra1018
