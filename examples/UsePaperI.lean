import Collatz.PaperI

#check PaperTernary.bandBound
#print axioms PaperTernary.bandBound
#check PaperNonunit.counterexample
#check PaperScale.energy

example (n : ℕ) :
    ¬ TreeSidon.Sidon
      (PaperNonunit.unrestricted (PaperNonunit.target n) 3 (PaperNonunit.cap n)) :=
  PaperNonunit.failure n
