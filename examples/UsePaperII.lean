import Collatz.PaperII

#check Assembly.wide_inverse_tree
#print axioms Assembly.wide_inverse_tree
#check Assembly.actual_orders
#check PaperII.exponent_bounds

example : Assembly.Conclusions (fun d => 2^(d^2)) (fun _ => 0) :=
  Assembly.square_height
