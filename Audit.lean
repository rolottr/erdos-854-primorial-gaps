import Obstruction

open Filter Erdos854

/-- The open question from Formal Conjectures, recorded as a proposition. -/
def PartII : Prop :=
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      c * (maxGap (kthPrimorial k) : ℝ) ≤ ((gapSet (kthPrimorial k)).card : ℝ)

example : (4 + 1) * maxGap (kthPrimorial (6 - 4)) < maxGap (kthPrimorial 6) := by
  have p : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have h₂ : kthPrimorial (6 - 4) = 6 := by
    change kthPrimorial 2 = 6
    simp [kthPrimorial, Finset.prod_range_succ]
  have h₆ : kthPrimorial 6 = 30030 := by
    simp [kthPrimorial, Finset.prod_range_succ, p]
  have h : 22 ∈ gapSet 30030 := by
    apply Obstruction.internal_gap (u := 9439) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    intro i hi hlo
    interval_cases i <;> decide +kernel
  have small : maxGap 6 = 4 := by
    unfold maxGap gapSet Erdos235.gaps
    rw [Obstruction.units_six]
    decide
  rw [h₂, h₆, small]
  exact lt_of_lt_of_le (by decide : (4 + 1) * 4 < 22) (Finset.le_sup (f := id) h)

#print axioms Obstruction.lower_tail
#print axioms Obstruction.bounded_hits
#print axioms Obstruction.few_at_maximum
#print axioms Obstruction.anchored_obstruction
#print axioms Obstruction.one_edit_bound
#print axioms Obstruction.one_edit_obstruction
#print axioms Obstruction.internal_gap
#print axioms Obstruction.endpoint_drop_iff
#print axioms Obstruction.drop_gap
#print axioms Obstruction.long_drop_bound
#print axioms Obstruction.subset_drop_bound
#print axioms Obstruction.sparse_support_barrier
#print axioms Obstruction.drop_pair_mem
#print axioms Obstruction.drop_card_transfer
#print axioms Obstruction.subgap_spacing
#print axioms Obstruction.subgap_spacing_periodic
#print axioms Obstruction.lower_survivor
#print axioms Obstruction.jump_spacing
#print axioms Obstruction.unit_in_window
#print axioms Obstruction.reserve_bound
#print axioms Obstruction.Ramp.nested
#print axioms Obstruction.Ramp.maximum
#print axioms Obstruction.Ramp.slow_step
#print axioms Obstruction.Ramp.lag_transfer
#print axioms Obstruction.Ramp.tip_bound
#print axioms Obstruction.Ramp.no_uniform_fraction
