import AllOrderDigonCircleIntersection

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

noncomputable def oddFinSum : (n : Nat) → (Fin n → R) → R
  | 0,_ => 0
  | n+1,f => f 0 + oddFinSum n (fun j=>f j.succ)

theorem oddFinSum_congr {n} {f g : Fin n→R} (e : ∀ j,f j=g j) :
    oddFinSum n f=oddFinSum n g := by rw [funext e]

theorem oddFinSum_submul {n} (a b : R) (f g : Fin n→R) :
    a*oddFinSum n f-b*oddFinSum n g=
    oddFinSum n (fun j=>a*f j-b*g j) := by
  induction n with
  | zero => grind [oddFinSum]
  | succ n ih =>
    simp only [oddFinSum]
    have e := ih (fun j=>f j.succ) (fun j=>g j.succ)
    grind

theorem oddFinSum_zero {n} (f : Fin n→R) (h : ∀ j,f j=0) : oddFinSum n f=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oddFinSum,h 0, ih (fun j=>f j.succ) (fun j=>h j.succ)]
    grind

theorem int_matrix_odd_pivots {n : Nat} (A : Fin n→Fin n→Int) (x : Fin n→R)
    (par : ∀ i j,∃ k : Int, A i j=(if i=j then 1 else 0)+2*k)
    (rows : ∀ i,oddFinSum n (fun j=>(A i j:R)*x j)=0) :
    ∀ i,x i=0 := by
  induction n with
  | zero => intro i;exact Fin.elim0 i
  | succ n ih =>
    let B : Fin n→Fin n→Int := fun i j=>A 0 0*A i.succ j.succ-A i.succ 0*A 0 j.succ
    have parB (i j : Fin n) : ∃ k : Int,B i j=(if i=j then 1 else 0)+2*k := by
      obtain ⟨c,hc⟩ := par 0 0
      obtain ⟨d,hd⟩ := par i.succ j.succ
      obtain ⟨e,he⟩ := par i.succ 0
      obtain ⟨f,hf⟩ := par 0 j.succ
      have ni : i.succ≠0 := Fin.succ_ne_zero i
      have nj : (0 : Fin (n+1))≠j.succ := (Fin.succ_ne_zero j).symm
      simp at hc
      simp [ni] at he
      simp [nj] at hf
      by_cases h : i=j
      · subst j
        simp at hd ⊢
        exact ⟨c+d+2*c*d-2*e*f,by unfold B;rw [hd,he,hf,hc];grind⟩
      · have hs : i.succ≠j.succ := fun e=>h (Fin.succ_inj.mp e)
        simp [h,hs] at hd ⊢
        exact ⟨d+2*c*d-2*e*f,by unfold B;rw [hd,he,hf,hc];grind⟩
    have rowsB (i : Fin n) : oddFinSum n (fun j=>(B i j:R)*x j.succ)=0 := by
      have h0 := rows (0 : Fin (n+1))
      have hi := rows i.succ
      rw [oddFinSum] at h0 hi
      have e : (A 0 0:R)*oddFinSum n (fun j=>(A i.succ j.succ:R)*x j.succ) -
          (A i.succ 0:R)*oddFinSum n (fun j=>(A 0 j.succ:R)*x j.succ)=0 := by grind
      rw [oddFinSum_submul] at e
      rw [←e]
      apply oddFinSum_congr
      intro j
      unfold B
      grind
    have tail (i : Fin n) : x i.succ=0 := ih B (fun j=>x j.succ) parB rowsB i
    have h0 := rows (0 : Fin (n+1))
    rw [oddFinSum,oddFinSum_zero _ (fun j=>by rw [tail j];grind)] at h0
    have p : A 0 0 ≠ 0 := by
      obtain ⟨j,hj⟩ := par 0 0
      simp at hj
      intro z
      omega
    have c : (A 0 0:R)≠0 := by
      intro h
      change ofRat (A 0 0 : Rat)=ofRat 0 at h
      have t := rat_injective (A 0 0 : Rat) 0 h
      exact p (Rat.intCast_eq_zero_iff.mp t)
    have q : (A 0 0:R)*x 0=0 := by grind
    intro i
    refine Fin.cases ?_ tail i
    exact zero_factor_right _ _ c q

#print axioms int_matrix_odd_pivots
end A359AllOrder
