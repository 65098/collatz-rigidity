import NetGraph
namespace C2Graph
open Finset NetGraph NetCharge CrossScale StreamPush

theorem incoming {S : Finset ℕ} {N : ℕ} (u : legal N S) :
    (pre S).filter (fun x => N ≤ x) =
      (Ico N (2*N)).filter (fun x => x%2=0 ∧ x/2 ∈ S) := by
  ext x
  rw [mem_filter,inverse,mem_filter,mem_Ico]
  constructor
  · rintro ⟨m,p⟩
    have l := mem_range.mp (u.1 m)
    unfold T at m l
    split at m <;> split at l <;> first | omega | exact ⟨⟨p,by omega⟩,by omega,m⟩
  · rintro ⟨⟨p,_⟩,e,m⟩
    exact ⟨by simpa [T,e] using m,p⟩

theorem outgoing {S : Finset ℕ} {N : ℕ} (u : legal N S) :
    S.filter (fun x => N ≤ T x) =
      S.filter (fun x => x%2=1 ∧ 2*N ≤ 3*x+1) := by
  ext x
  rw [mem_filter,mem_filter]
  by_cases p : x ∈ S
  · have l := mem_range.mp (u.1 p)
    simp only [p,true_and,T]
    split <;> omega
  simp [p]

theorem boundary {S : Finset ℕ} {N : ℕ} (u : legal N S) :
    value S = amount ((Ico N (2*N)).filter (fun x => x%2=0 ∧ x/2 ∈ S)) -
      amount (S.filter (fun x => x%2=1 ∧ 2*N ≤ 3*x+1)) := by
  rw [NetGraph.boundary u,incoming u,outgoing u]
#print axioms incoming
#print axioms outgoing
#print axioms boundary
end C2Graph
