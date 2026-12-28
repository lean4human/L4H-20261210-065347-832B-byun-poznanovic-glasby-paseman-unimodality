import Target
import RatioBound

theorem wishpool_solution : wishpool_target_prop := by
  intro m L a hm hl ha
  apply GP.reduction ha hm (L:=L)
  intro i hi _
  by_cases he : L = 1
  · subst L
    exact GP.linear hi ha
  obtain ⟨q,rfl⟩ : ∃ q, L = q+2 := ⟨L-2,by omega⟩
  have h := GP.jump_bound (by omega : 2 ≤ i+1) ha q
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
  rw [show (i:ℝ)+1+1=i+2 by ring] at h
  exact h
