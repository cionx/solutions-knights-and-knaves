have hA : isKnave A
· knave_to_knight
  intro hA
  have h1 := knight_said stA hA
  unfold allKnaves at h1
  have h2 := h1.left
  contradiction

have h1 := knave_said stA hA
unfold allKnaves at h1
rw [not_and_or, not_and_or] at h1
knave_to_knight at h1

have hC : isKnight C
· cases h1
  · knight_to_knave at h
    contradiction
  · cases h
    · have hB : isKnight B := h_1
      have h2 := knight_said stB hB
      unfold exactlyOneIsKnave at h2
      rw [eq_true hA, eq_true h_1] at h2
      simp at h2
      have h3 := isKnave_notisKnightIff.mp hA
      have h4 := isKnight_notisKnaveIff.mp hB
      rw [eq_false h3, eq_false h4] at h2
      simp at h2
      exact h2
    · have hC : isKnight C := h_1
      exact hC

exact ⟨hA, hC⟩
