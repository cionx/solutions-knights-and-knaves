have hB : isKnave B
· knave_to_knight
  intro hB
  have stA := knight_said stB hB
  have h1 := isKnight_notisKnaveIff.mp hB
  have hC := said_knave stC h1
  knight_or_knave A with hA hA
  · have h2 := knight_said stA hA
    have h3 := isKnight_notisKnaveIff.mp hA
    unfold oneisknight at h2
    rw [eq_false h3, eq_false h1] at h2
    simp at h2
  · have h2 := knave_said stA hA
    unfold oneisknight at h2
    rw [eq_true hA, eq_true hB, eq_true hC] at h2
    simp at h2

have hC := said_knight stC hB

exact ⟨hB, hC⟩
