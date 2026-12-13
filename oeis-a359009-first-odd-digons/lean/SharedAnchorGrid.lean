import Lean

namespace A359009.SharedAnchorGrid

def landing (n j : Int) : Int := (n+2*j)%(2*n)

def StrictBetween (x a b : Int) : Prop := a<x ∧ x<b ∨ b<x ∧ x<a

def Hit (n i j : Int) : Prop :=
  ∃ t : Int, 0<t ∧ t<2*n ∧ t%2=0 ∧ t≠2*(n-i) ∧ StrictBetween t n (landing n j)

theorem landing_upper {n j : Int} (h : 0<j) (hj : 2*j<n) :
    landing n j=n+2*j := by
  unfold landing
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem landing_lower {n j : Int} (h : n<2*j) (hj : j<n) :
    landing n j=2*j-n := by
  unfold landing
  rw [show n+2*j=(2*j-n)+2*n by omega,Int.add_emod_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem interior_hit {n i j : Int} (hn : n%2=1) (hj : 2≤j) (hjn : j≤n-2) :
    Hit n i j := by
  by_cases h : 2*j<n
  · have E := landing_upper (by omega : 0<j) h
    by_cases h0 : n+1=2*(n-i)
    · exact ⟨n+3,by omega,by omega,by omega,by omega,.inl ⟨by omega,by omega⟩⟩
    · exact ⟨n+1,by omega,by omega,by omega,h0,.inl ⟨by omega,by omega⟩⟩
  · have E := landing_lower (by omega : n<2*j) (by omega : j<n)
    by_cases h0 : n-1=2*(n-i)
    · exact ⟨n-3,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega⟩⟩
    · exact ⟨n-1,by omega,by omega,by omega,h0,.inr ⟨by omega,by omega⟩⟩

theorem both_neighbors_hit {n : Int} (hn : n%2=1) (hn3 : 3≤n) :
    Hit n 1 (n-1) := by
  have E := landing_lower (by omega : n<2*(n-1)) (by omega : n-1<n)
  exact ⟨n-1,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega⟩⟩

/-- For circles with one shared polygon endpoint, one of the two nonshared anchors
has an available even crossing label strictly between the shared and other crossings. -/
theorem one_hit {n i j : Int} (hn : n%2=1) (hn3 : 3≤n)
    (hi0 : 0<i) (hin : i<n) (hj0 : 0<j) (hjn : j<n) (hij : i≠j) :
    Hit n i j ∨ Hit n j i := by
  by_cases hj : 2≤j ∧ j≤n-2
  · exact .inl (interior_hit hn hj.1 hj.2)
  by_cases hi : 2≤i ∧ i≤n-2
  · exact .inr (interior_hit hn hi.1 hi.2)
  have hh : (i=1 ∧ j=n-1) ∨ (i=n-1 ∧ j=1) := by omega
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (both_neighbors_hit hn hn3)
  · exact .inr (both_neighbors_hit hn hn3)

theorem label_representative {n i t : Int} (hn : 0<n) (t0 : 0<t) (tb : t<2*n)
    (te : t%2=0) (hi : 0<i) (hib : i<n) (hNA : t≠2*(n-i)) :
    ∃ v : Int, 0<v ∧ v<n ∧ v≠i ∧ (2*n) ∣ (2*(v-i)-t) := by
  let v := (i+t/2)%n
  have vl : 0≤v := Int.emod_nonneg _ (by omega)
  have vu : v<n := Int.emod_lt_of_pos _ hn
  have shift : v = i+t/2 ∨ v=i+t/2-n := by
    by_cases h : i+t/2<n
    · exact .inl (Int.emod_eq_of_lt (by omega) h)
    · right
      unfold v
      rw [show i+t/2=(i+t/2-n)+n by omega,Int.add_emod_right]
      have en : (i+t/2-n)%n=i+t/2-n := Int.emod_eq_of_lt (by omega) (by omega)
      omega
  rcases shift with h|h
  · exact ⟨v,by omega,vu,by omega,⟨0,by omega⟩⟩
  · exact ⟨v,by omega,vu,by omega,⟨-1,by omega⟩⟩

end A359009.SharedAnchorGrid

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    unless env.isImportedConst name do
      if let .axiomInfo _ := info then throwError "unexpected custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
