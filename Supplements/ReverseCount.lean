import Proofs.ReverseTable
namespace ReverseSieve
def excluded (a : Nat) : Bool :=
  table.any fun r => a % modulus r == r.residue

theorem exact_exclusion (a : Nat) : excluded a = true ↔ ¬ Allowed table a := by
  simp [excluded,Allowed]

def counted (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => counted f n + if f n then 1 else 0

set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
theorem census :
    table.length = 40 ∧
    counted (fun a => a%3 != 0) 6561 = 4374 ∧
    counted excluded 6561 = 2044 ∧
    counted (fun a => excluded a && a%3 == 0) 6561 = 0 := by decide +kernel

#print axioms census
end ReverseSieve
#print axioms ReverseSieve.exact_exclusion
