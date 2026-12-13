import Mathlib

open scoped BigOperators

abbrev CourtielLatticePoint (d : ℕ) := Fin d → ℤ

abbrev CourtielLatticeStep {d : ℕ} (S : Finset (CourtielLatticePoint d)) :=
  {s : CourtielLatticePoint d // s ∈ S}

/-- Unweighted origin walks. The list of vertices includes the origin and the final vertex.
A negative length contributes zero. -/
noncomputable def courtielOrthantWalkCount {d : ℕ}
    (S : Finset (CourtielLatticePoint d)) (endpoint : CourtielLatticePoint d)
    (length : ℤ) : ℕ := by
  classical
  exact match length with
  | Int.negSucc _ => 0
  | Int.ofNat n =>
    ∑ steps : Fin n → CourtielLatticeStep S,
      let word := List.ofFn steps
      let advance := fun (p : CourtielLatticePoint d) (s : CourtielLatticeStep S) => p + s.val
      if (∀ p ∈ word.scanl advance 0, ∀ k : Fin d, 0 ≤ p k) ∧
          word.foldl advance 0 = endpoint
      then 1 else 0

/-- Conjecture 22 of Courtiel, Melczer, Mishna and Raschel, equation (37). -/
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (S : Finset (CourtielLatticePoint d)) (μ : CourtielLatticeStep S → ℝ),
    (∀ (i : Fin d → ℕ) (n : ℕ),
      (∑ s : CourtielLatticeStep S,
        μ s * (courtielOrthantWalkCount S (fun k => (i k : ℤ) - s.val k)
          ((n : ℤ) - 1) : ℝ)) = 0) →
    ∀ s : CourtielLatticeStep S, μ s = 0
