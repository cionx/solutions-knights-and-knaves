have b : isKnave B := said_knave hB dsl_iamknave
have c : isKnight C := said_knight hC b
exact ⟨b, c⟩
