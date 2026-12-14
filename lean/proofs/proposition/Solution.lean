import Target

private def east : CourtielLatticePoint 3 := ![1, 0, 0]
private def west : CourtielLatticePoint 3 := ![-1, 0, 0]
private def blockedVector : CourtielLatticePoint 3 := ![0, -1, 2]
private def secondHidden : CourtielLatticePoint 3 := ![0, 2, -1]
private def thirdHidden : CourtielLatticePoint 3 := ![0, -1, -1]

private def steps3 : Finset (CourtielLatticePoint 3) :=
  {east, west, blockedVector, secondHidden, thirdHidden}

private def hiddenStep : CourtielLatticeStep steps3 :=
  ⟨blockedVector, by simp [steps3]⟩

private def advance (p : CourtielLatticePoint 3) (s : CourtielLatticeStep steps3) :
    CourtielLatticePoint 3 := p + s.val

private theorem invariant (word : List (CourtielLatticeStep steps3))
    (p : CourtielLatticePoint 3) (h1 : p 1 = 0) (h2 : p 2 = 0)
    (legal : ∀ q ∈ word.scanl advance p, ∀ k, 0 ≤ q k) :
    word.foldl advance p 1 = 0 := by
  induction word generalizing p with
  | nil => exact h1
  | cons a word ih =>
    have tailLegal : ∀ q ∈ word.scanl advance (advance p a), ∀ k, 0 ≤ q k := by
      intro q hq
      apply legal q
      rw [List.scanl_cons]
      exact List.mem_cons_of_mem _ hq
    have firstLegal : ∀ k, 0 ≤ advance p a k :=
      tailLegal _ (by cases word <;> simp [List.scanl_cons])
    have hm := a.property
    have ha : a.val = east ∨ a.val = west ∨ a.val = blockedVector ∨
        a.val = secondHidden ∨ a.val = thirdHidden := by
      simpa [steps3] using hm
    have nextZero : advance p a 1 = 0 ∧ advance p a 2 = 0 := by
      change p 1 + a.val 1 = 0 ∧ p 2 + a.val 2 = 0
      rcases ha with ha | ha | ha | ha | ha
      · simp [h1, h2, ha, east]
      · simp [h1, h2, ha, west]
      · have hn := firstLegal 1
        simp [advance, h1, ha, blockedVector] at hn
      · have hn := firstLegal 2
        simp [advance, h2, ha, secondHidden] at hn
      · have hn := firstLegal 1
        simp [advance, h1, ha, thirdHidden] at hn
    exact ih (advance p a) nextZero.1 nextZero.2 tailLegal

private theorem hiddenPredecessorCount (i : Fin 3 → ℕ) (length : ℤ) :
    courtielOrthantWalkCount steps3 (fun k => (i k : ℤ) - blockedVector k) length = 0 := by
  classical
  cases length with
  | negSucc m => rfl
  | ofNat m =>
    unfold courtielOrthantWalkCount
    apply Finset.sum_eq_zero
    intro word _
    change (if (∀ p ∈ (List.ofFn word).scanl advance 0, ∀ k, 0 ≤ p k) ∧
        (List.ofFn word).foldl advance 0 = (fun k => (i k : ℤ) - blockedVector k)
      then (1 : ℕ) else 0) = 0
    split_ifs with valid
    · change (∀ p ∈ (List.ofFn word).scanl advance 0, ∀ k, 0 ≤ p k) ∧
        (List.ofFn word).foldl advance 0 = (fun k => (i k : ℤ) - blockedVector k) at valid
      have hz := invariant (List.ofFn word) 0 rfl rfl valid.1
      rw [valid.2] at hz
      have hi : 0 ≤ (i 1 : ℤ) := by positivity
      simp [blockedVector] at hz
      omega
    · rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro conjecture
  let coefficients : CourtielLatticeStep steps3 → ℝ := fun s => if s = hiddenStep then 1 else 0
  have vanishes : ∀ (i : Fin 3 → ℕ) (n : ℕ),
      (∑ s : CourtielLatticeStep steps3, coefficients s *
        (courtielOrthantWalkCount steps3 (fun k => (i k : ℤ) - s.val k)
          ((n : ℤ) - 1) : ℝ)) = 0 := by
    intro i n
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s = hiddenStep
    · subst s
      have hz := hiddenPredecessorCount i ((n : ℤ) - 1)
      have coeff : coefficients hiddenStep = 1 := by simp [coefficients]
      rw [coeff]
      change 1 * (courtielOrthantWalkCount steps3
        (fun k => (i k : ℤ) - blockedVector k) ((n : ℤ) - 1) : ℝ) = 0
      simp [hz]
    · simp [coefficients, hs]
  have h := conjecture 3 steps3 coefficients vanishes hiddenStep
  simp [coefficients] at h
