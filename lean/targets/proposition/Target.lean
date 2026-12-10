import Mathlib

def wishpool_target_prop : Prop :=
  let Quintic := ℝ × ℝ × ℝ × ℝ × ℝ
  let evalQuintic {R : Type} [Ring R] (c : Quintic) (coeff : ℝ → R) (x : R) : R :=
    let (a4, a3, a2, a1, a0) := c
    ((((x + coeff a4) * x + coeff a3) * x + coeff a2) * x + coeff a1) * x + coeff a0
  let hasFiveDistinctRealRoots (c : Quintic) : Prop :=
    ∃ r1 r2 r3 r4 r5 : ℝ,
      r1 < r2 ∧ r2 < r3 ∧ r3 < r4 ∧ r4 < r5 ∧
        evalQuintic c id r1 = 0 ∧ evalQuintic c id r2 = 0 ∧ evalQuintic c id r3 = 0 ∧
        evalQuintic c id r4 = 0 ∧ evalQuintic c id r5 = 0
  let Base := ℝ × ℝ
  let Phase := Base × (ℝ × ℝ)
  let baseProjection (x : Phase) : Base := x.1
  let discriminant (q : Base) : ℝ := q.1 ^ 2 - 4 * q.2
  let complexRegion : Set Base := {q | discriminant q < 0}
  let realRegion : Set Base := {q | 0 < discriminant q}

  let potentials (c : Quintic) (q : Base) : ℝ × ℝ :=
    let (a4, a3, a2, a1, a0) := c
    [1, a4, a3, a2, a1, a0].foldl
      (fun (remainder : ℝ × ℝ) a =>
        (remainder.2 - q.1 * remainder.1, a - q.2 * remainder.1))
      (0, 0)
  let hamiltonian (c : Quintic) (x : Phase) : ℝ :=
    let (w, _) := x.1
    let (pw, pz) := x.2
    (2 * pw * pz + w * pz ^ 2) / 2 + (potentials c x.1).1
  let firstIntegral (c : Quintic) (x : Phase) : ℝ :=
    let (w, z) := x.1
    let (pw, pz) := x.2
    (-(pw ^ 2) - 2 * w * pw * pz + (z - w ^ 2) * pz ^ 2) / 2 -
      (potentials c x.1).2
  let commonLevel (c : Quintic) (h f : ℝ) (region : Set Base) : Set Phase :=
    {x | baseProjection x ∈ region ∧ hamiltonian c x = h ∧ firstIntegral c x = f}

  let isFiberComponent (fiber component : Set ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
    IsConnected component ∧ component ⊆ fiber ∧
      ∀ larger : Set ((ℝ × ℝ) × (ℝ × ℝ)),
        IsConnected larger → component ⊆ larger → larger ⊆ fiber → larger ⊆ component
  let drawsComponents {n : ℕ} (fiber : Set Phase) (plot : Fin n → Set Base) : Prop :=
    ∃ components : Fin n ≃ {s : Set Phase // isFiberComponent fiber s},
      ∀ i, plot i = Set.image baseProjection (components i).val

  let upperRoot (q : Base) : ℝ := (-q.1 + Real.sqrt (discriminant q)) / 2
  let lowerRoot (q : Base) : ℝ := (-q.1 - Real.sqrt (discriminant q)) / 2
  let separation (c : Quintic) (h f t : ℝ) : ℝ := t * h - f - evalQuintic c id t
  let complexSeparation (c : Quintic) (h f : ℝ) (t : ℂ) : ℂ :=
    t * (h : ℂ) - (f : ℂ) - evalQuintic c (fun a => (a : ℂ)) t

  let PlotInterval := Option ℝ × Option ℝ
  let intervalContains (interval : PlotInterval) (t : ℝ) : Prop :=
    (∀ a : ℝ, interval.1 = some a → a ≤ t) ∧
      (∀ b : ℝ, interval.2 = some b → t ≤ b)
  let sameNonnegativeInterval (p : ℝ → ℝ) (s t : ℝ) : Prop :=
    ∀ u : ℝ, min s t ≤ u → u ≤ max s t → 0 ≤ p u
  let isMaximalNonnegative (interval : PlotInterval) (p : ℝ → ℝ) : Prop :=
    ∃ t : ℝ, intervalContains interval t ∧
      ∀ s : ℝ, intervalContains interval s ↔ sameNonnegativeInterval p t s

  let OrderedCell := PlotInterval × PlotInterval
  let cellPoints (cell : OrderedCell) : Set Base :=
    {q | q ∈ realRegion ∧
      intervalContains cell.1 (upperRoot q) ∧ intervalContains cell.2 (lowerRoot q)}
  let isAdmissibleCell (cell : OrderedCell) (p : ℝ → ℝ) : Prop :=
    isMaximalNonnegative cell.1 p ∧ isMaximalNonnegative cell.2 p ∧
      ∃ s t : ℝ, t < s ∧ intervalContains cell.1 s ∧ intervalContains cell.2 t

  let signChoices (hasTurningPoint : Prop) : ℕ :=
    @ite ℕ hasTurningPoint (Classical.propDecidable hasTurningPoint) 1 2
  let complexCount (c : Quintic) (h f : ℝ) : ℕ :=
    signChoices (∃ t : ℂ, 0 < t.im ∧ complexSeparation c h f t = 0)
  let realCountAt (p : ℝ → ℝ) (s t : ℝ) : ℕ :=
    let hasMotion := 0 ≤ p s ∧ 0 ≤ p t
    @ite ℕ hasMotion (Classical.propDecidable hasMotion)
      (signChoices (∃ a b : ℝ, b < a ∧
        sameNonnegativeInterval p s a ∧ sameNonnegativeInterval p t b ∧ p a = 0) *
      signChoices (∃ a b : ℝ, b < a ∧
        sameNonnegativeInterval p s a ∧ sameNonnegativeInterval p t b ∧ p b = 0))
      0

  ∀ c : Quintic, hasFiveDistinctRealRoots c →
    ∀ h f : ℝ,
      ∃ (n : ℕ) (cells : Fin n → OrderedCell),
        drawsComponents (commonLevel c h f complexRegion)
          (fun _ : Fin (complexCount c h f) => complexRegion) ∧
        drawsComponents (commonLevel c h f realRegion)
          (fun i : Fin n => cellPoints (cells i)) ∧
        (∀ i : Fin n, isAdmissibleCell (cells i) (separation c h f)) ∧
        (∀ q : Base, q ∈ realRegion →
          Nat.card {i : Fin n // q ∈ cellPoints (cells i)} =
            realCountAt (separation c h f) (upperRoot q) (lowerRoot q))
