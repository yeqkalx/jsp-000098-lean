import JSP000098.Main

/-!
# Final Axiom & Signature Audit for JSP-000098 (Erdős Problem #81)

Run `lake env lean JSP000098/AxiomCheck.lean` to verify the exact types and axiom dependencies
of all three main theorems. Every theorem must depend only on a subset of
`{propext, Classical.choice, Quot.sound}`.
-/

#check @JSP000098.erdos_81_upper
#check @JSP000098.erdos_81_lower
#check @JSP000098.erdos_81_eventual_exact

#print axioms JSP000098.erdos_81_upper
#print axioms JSP000098.erdos_81_lower
#print axioms JSP000098.erdos_81_eventual_exact
