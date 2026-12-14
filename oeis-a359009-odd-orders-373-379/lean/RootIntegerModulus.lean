import OddRootIntegralSpan
import OddRootParityUnits

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

theorem int_matrix_mod_identity {n : Nat} (m : Int) (hm : 2≤m) (A : Fin n→Fin n→Int) (x : Fin n→R)
    (par : ∀ i j,∃ k : Int, A i j=(if i=j then 1 else 0)+m*k)
    (rows : ∀ i,oddFinSum n (fun j=>(A i j:R)*x j)=0) :
    ∀ i,x i=0 := by
  induction n with
  | zero => intro i;exact Fin.elim0 i
  | succ n ih =>
    let B : Fin n→Fin n→Int := fun i j=>A 0 0*A i.succ j.succ-A i.succ 0*A 0 j.succ
    have parB (i j : Fin n) : ∃ k : Int,B i j=(if i=j then 1 else 0)+m*k := by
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
        exact ⟨c+d+m*c*d-m*e*f,by unfold B;rw [hd,he,hf,hc];grind⟩
      · have hs : i.succ≠j.succ := fun e=>h (Fin.succ_inj.mp e)
        simp [h,hs] at hd ⊢
        exact ⟨d+m*c*d-m*e*f,by unfold B;rw [hd,he,hf,hc];grind⟩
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
      by_cases k : j<0
      · have u : m*j≤ -2 := by
          have t : 0≤m*(-1-j) := Int.mul_nonneg (by omega) (by omega)
          grind only
        omega
      · have u : 0≤m*j := Int.mul_nonneg (by omega) (by omega)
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

theorem Polygon.no_reciprocal_root_integer {n} (P : Polygon n) (hn : 0<n) (m : Int) (hm : 2≤m) (c : Fin n→Int)
    (hy : (m:R)*oddFinSum n (fun j=>(c j:R)*(P.vert j).y)=0) :
    (m:R)*oddFinSum n (fun j=>(c j:R)*(P.vert j).x)≠1 := by
  intro hx
  let A (i j : Fin n) : Int := (if i=j then 1 else 0)-m*c (oddUnshift i j)
  have par (i j : Fin n) : ∃ k : Int,A i j=(if i=j then 1 else 0)+m*k :=
    ⟨-c (oddUnshift i j),by unfold A;grind⟩
  have rows (i : Fin n) : oddFinSum n (fun j=>(A i j:R)*(P.vert j).x)=0 := by
    have e : oddFinSum n (fun j=>(A i j:R)*(P.vert j).x)=
        oddFinSum n (fun j=>if i=j then (P.vert j).x else 0)-
        (m:R)*oddFinSum n (fun j=>(c (oddUnshift i j):R)*(P.vert j).x) := by
      have q := oddFinSum_submul 1 (m:R) (fun j=>if i=j then (P.vert j).x else 0)
        (fun j=>(c (oddUnshift i j):R)*(P.vert j).x)
      have w : (1:R)*oddFinSum n (fun j=>if i=j then (P.vert j).x else 0)=
          oddFinSum n (fun j=>if i=j then (P.vert j).x else 0) := by grind
      rw [w] at q
      rw [q]
      apply oddFinSum_congr
      intro j
      by_cases h : i=j <;> simp [A,h] <;> grind
    rw [e,oddFinSum_single,P.odd_sum_cyclic]
    grind only
  have v := int_matrix_mod_identity m hm A (fun i=>(P.vert i).x) par rows ⟨0,hn⟩
  change (1:R)=0 at v
  grind

def RootDivisible {n} (P : Polygon n) (m : Int) (p : Point R) : Prop :=
  ∃ q, RootIntegral P q ∧ p=scale (m:R) q

theorem RootDivisible.one_false {n} (P : Polygon n) (hn : 0<n) (m : Int) (hm : 2≤m) :
    ¬ RootDivisible P m Point.one := by
  rintro ⟨q,h,e⟩
  obtain ⟨c,cx,cy⟩ := h.coeff
  have x := congrArg Point.x e
  have y := congrArg Point.y e
  change (1:R)=(m:R)*q.x at x
  change (0:R)=(m:R)*q.y at y
  exact P.no_reciprocal_root_integer hn m hm c (by rw [cy,←y]) (by rw [cx,←x])

#print axioms RootDivisible.one_false
end A359AllOrder
