import OddRootNoHalfMatrix
import AllOrderDigonPolygon

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

theorem oddFinSum_fold {n} (f : Fin n→R) :
    oddFinSum n f=(List.finRange n).foldr (fun j a=>f j+a) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oddFinSum,List.finRange_succ,List.foldr_cons,List.foldr_map,ih]

theorem oddFinSum_perm {n} (f : Fin n→R) (g : Fin n→Fin n)
    (inj : Function.Injective g) (surj : Function.Surjective g) :
    oddFinSum n (fun j=>f (g j))=oddFinSum n f := by
  have nd : ((List.finRange n).map g).Nodup :=
    List.Pairwise.map _ (fun _ _ h e=>h (inj e)) (List.nodup_finRange n)
  have perm : List.Perm ((List.finRange n).map g) (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
    intro j
    simp only [List.mem_finRange,iff_true]
    obtain ⟨i,e⟩ := surj j
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,e⟩
  simp only [oddFinSum_fold]
  simpa only [List.foldr_map] using perm.foldr_eq' (f:=fun j a=>f j+a) (fun _ _ _ _ _=>by grind only) (0:R)

theorem oddFinSum_scalar {n} (r : R) (f : Fin n→R) :
    r*oddFinSum n f=oddFinSum n (fun j=>r*f j) := by
  have h := oddFinSum_submul r 0 f (fun _=>0)
  have L : r*oddFinSum n f-0*oddFinSum n (fun _=>0)=r*oddFinSum n f := by grind
  rw [L] at h
  exact h.trans (oddFinSum_congr (fun _=>by grind))

theorem oddFinSum_add {n} (f g : Fin n→R) :
    oddFinSum n f+oddFinSum n g=oddFinSum n (fun j=>f j+g j) := by
  have h := oddFinSum_submul 1 (-1) f g
  have e : 1*oddFinSum n f-(-1)*oddFinSum n g=oddFinSum n f+oddFinSum n g := by grind
  rw [e] at h
  exact h.trans (oddFinSum_congr (fun _=>by grind))

theorem oddFinSum_single {n} (i : Fin n) (f : Fin n→R) :
    oddFinSum n (fun j=>if i=j then f j else 0)=f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k=>?_) i
    · rw [oddFinSum]
      have e : (fun j : Fin n=>if (0 : Fin (n+1))=j.succ then f j.succ else 0)=(fun _=>0) := by
        funext j
        simp [show (0 : Fin (n+1))≠j.succ from (Fin.succ_ne_zero j).symm]
      rw [e,oddFinSum_zero _ (fun _=>rfl)]
      simp [Lean.Grind.Semiring.add_zero]
    · rw [oddFinSum]
      simp only [ite_eq_right (Fin.succ_ne_zero k),Fin.succ_inj]
      rw [ih k (fun j=>f j.succ)]
      grind

noncomputable def oddUnshift {n} (i j : Fin n) : Fin n := Classical.choose (shift_surjective i j)

theorem oddUnshift_right {n} (i j : Fin n) : shifted i (oddUnshift i j)=j :=
  Classical.choose_spec (shift_surjective i j)

theorem oddUnshift_left {n} (P : Polygon n) (i j : Fin n) : oddUnshift i (shifted i j)=j :=
  P.shift_injective i (oddUnshift_right i (shifted i j))

theorem Polygon.odd_sum_cyclic {n} (P : Polygon n) (c : Fin n→Int) (i : Fin n) :
    oddFinSum n (fun j=>(c (oddUnshift i j):R)*(P.vert j).x)=
    (P.vert i).x*oddFinSum n (fun j=>(c j:R)*(P.vert j).x)-
      (P.vert i).y*oddFinSum n (fun j=>(c j:R)*(P.vert j).y) := by
  rw [oddFinSum_submul]
  have h := oddFinSum_perm (fun j=>(c (oddUnshift i j):R)*(P.vert j).x)
    (shifted i) (P.shift_injective i) (shift_surjective i)
  rw [←h]
  apply oddFinSum_congr
  intro j
  rw [oddUnshift_left P,P.shift_vert]
  grind [turn,Point.cmul]

theorem Polygon.no_half_root_integer {n} (P : Polygon n) (hn : 0<n) (c : Fin n→Int)
    (hy : oddFinSum n (fun j=>(c j:R)*(P.vert j).y)=0) :
    oddFinSum n (fun j=>(c j:R)*(P.vert j).x)≠1/2 := by
  intro hx
  let A (i j : Fin n) : Int := (if i=j then 1 else 0)-2*c (oddUnshift i j)
  have par (i j : Fin n) : ∃ k : Int,A i j=(if i=j then 1 else 0)+2*k :=
    ⟨-c (oddUnshift i j),by unfold A;grind⟩
  have rows (i : Fin n) : oddFinSum n (fun j=>(A i j:R)*(P.vert j).x)=0 := by
    have e : oddFinSum n (fun j=>(A i j:R)*(P.vert j).x)=
        oddFinSum n (fun j=>if i=j then (P.vert j).x else 0)-
        2*oddFinSum n (fun j=>(c (oddUnshift i j):R)*(P.vert j).x) := by
      have q := oddFinSum_submul 1 2 (fun j=>if i=j then (P.vert j).x else 0)
        (fun j=>(c (oddUnshift i j):R)*(P.vert j).x)
      have w : (1:R)*oddFinSum n (fun j=>if i=j then (P.vert j).x else 0)=
          oddFinSum n (fun j=>if i=j then (P.vert j).x else 0) := by grind
      rw [w] at q
      rw [q]
      apply oddFinSum_congr
      intro j
      by_cases h : i=j <;> simp [A,h] <;> grind
    rw [e,oddFinSum_single,P.odd_sum_cyclic,hx,hy]
    grind
  have v := int_matrix_odd_pivots A (fun i=>(P.vert i).x) par rows ⟨0,hn⟩
  change (1:R)=0 at v
  grind

#print axioms Polygon.no_half_root_integer
end A359AllOrder
