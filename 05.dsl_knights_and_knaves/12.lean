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
constructor
· exact hA
· cases h1
  · knight_to_knave at h
    contradiction
  · constructor
    · cases h
      · have hB : isKnight B := h_1
        exact hB
      · have hC : isKnight C := h_1
        knight_to_knave
        intro hB
        have h := knave_said stB hB
        unfold oneisknight at h
        rw [eq_true hA, eq_true hB, eq_true hC] at h
        simp at h
    · cases h
      · have hB := h_1
        have h := knight_said stB hB
        unfold oneisknight at h
        have h1 := isKnave_notisKnightIff.mp hA
        have h2 := isKnight_notisKnaveIff.mp hB
        rw [eq_true hA, eq_true hB, eq_false h1, eq_false h2] at h
        simp at h
        exact h
      · have hC := h_1
        knight_or_knave B with hB hB
        · have h1 := knight_said stB hB
          unfold oneisknight at h1
          have h2 := isKnight_notisKnaveIff.mp hB
          rw [eq_true hA, eq_true hB, eq_true hC, eq_false h2] at h1
          simp at h1
          exact h1
        · have h1 := knave_said stB hB
          unfold oneisknight at h1
          rw [eq_true hA, eq_true hB, eq_true hC] at h1
          simp at h1
