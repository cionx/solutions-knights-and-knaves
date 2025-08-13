rw [stI] at stR
simp at stR

have lem (P : Prop) : P ∨ ¬ P
· by_contra h
  rw [not_or] at h
  exact h.right h.left

have hR := stR
rw [eq_true (lem Robert)] at hR
simp at hR
have hI := stI.mpr hR
exact ⟨hR, hI⟩
