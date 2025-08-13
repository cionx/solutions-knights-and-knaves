by_contra hC
knave_to_knight at hC
rw [eq_true hC] at stB
simp at stB
knight_or_knave B with hB hB
· have h1 := knight_said stB hB
  have h2 := knight_said stA h1
  exact not_isKnight_and_isKnave hB h2
· have h1 := knave_said stB hB
  knight_to_knave at h1
  have h2 := knave_said stA h1
  contradiction
