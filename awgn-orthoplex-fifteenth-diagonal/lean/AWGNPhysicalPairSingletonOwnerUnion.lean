import AWGNSecondUnionFrame
import AWGNFiniteEnergyEmbedding
import AWGNPhysicalTwoPairOwnerMask
import AWGNPhysicalTwoPairInitialPackets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_single finSum_zero CoordinateIndependent)

theorem independent_injective_owner_subframe {r n d : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W)
    (p : Fin r→Fin n) (pi : ∀ i j,p i=p j→i=j) :
    CoordinateIndependent (fun i=>W (p i)) := by
  classical
  intro a zero i
  let c : Fin n→R := fun j=>finSum (fun l=>mask (p l) j (a l))
  have choose i : c (p i)=a i := by
    have E : (fun l=>mask (p l) (p i) (a l))=(fun l=>if l=i then a i else 0) := by
      funext j
      by_cases e : j=i
      · subst j;simp [mask]
      · have N : p j≠p i := fun h=>e (pi j i h)
        simp [mask,e,N]
    dsimp [c]
    rw [E,finSum_single]
  have transfer (j : Fin n) (k : Fin d) :
      c j*W j k=finSum (fun l=>mask (p l) j (a l*W (p l) k)) := by
    unfold c
    rw [AwgnFieldToolkit.mul_comm,←AwgnFieldProjection.finSum_scale]
    congr 1
    funext l
    by_cases H : p l=j
    · simp [mask,H,AwgnFieldToolkit.mul_comm]
    · simp [mask,H,AwgnFieldToolkit.mul_zero]
  have hc k : finSum (fun j=>c j*W j k)=0 := by
    have E : (fun j=>c j*W j k)=(fun j=>finSum (fun l=>mask (p l) j (a l*W (p l) k))) :=
      funext (fun j=>transfer j k)
    rw [E,bucket_total]
    exact zero k
  simpa only [choose i] using hW c hc (p i)

theorem disjoint_owner_row_append_injective {ra rb n : Nat} (p : Fin ra→Fin n) (q : Fin rb→Fin n)
    (pi : ∀ i j,p i=p j→i=j) (qi : ∀ i j,q i=q j→i=j)
    (dis : ∀ i j,p i≠q j) :
    let z : Fin (ra+rb)→Fin n := fun i=>Fin.addCases p q i
    ∀ i j,z i=z j→i=j := by
  intro z i j
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · intro H
      simp only [z,Fin.addCases_left] at H
      rw [pi i j H]
    · intro H
      simp only [z,Fin.addCases_left,Fin.addCases_right] at H
      exact False.elim (dis i j H)
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · intro H
      simp only [z,Fin.addCases_left,Fin.addCases_right] at H
      exact False.elim (dis j i H.symm)
    · intro H
      simp only [z,Fin.addCases_right] at H
      rw [qi i j H]

theorem physical_pair_initial_owner_union {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t))
    (o : Fin n→CentroidBlock m) (A B : Fin 2→CentroidBlock m) (T : CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin d→R) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K S : R) (v : CentroidBlock m→Fin d→R)
    (a : PhysicalPairInitialPacket W W0 o A Z good s K S v)
    (b : PhysicalPairInitialPacket W W0 o B Z good s K S v)
    (ta : ∀ i,T≠A i) :
    ∃ rb : Nat,∃ u : Fin rb→Fin n,
    let p : Fin (a.r+rb)→Fin n := Fin.addCases a.p u
    (∀ i j,p i=p j→i=j) ∧
    (∀ i,o (p (Fin.castAdd rb i))=A (a.rho i)) ∧ (∀ j,o (p (Fin.natAdd a.r j))=T) ∧
    (∀ t,CoordinateIndependent (fun i=>W t (p i))) ∧
    (∀ t,CoordinateIndependent (fun j : Fin rb=>W t (p (Fin.natAdd a.r j)))) ∧
    let live := fun i=>(∀ j,o i≠A j) ∧ o i≠T ∧ ∀ l,o i≠B l
    ∃ isB : Fin n→Bool,∃ owner : Fin n→Fin 2,
    (∀ i,isB i=true→o i=B (owner i)) ∧ (∀ i,isB i=true→∃ j,b.p j=i) ∧
    ∀ i,isB i=false→live i ∨ ∃ j,p j=i := by
  obtain ⟨ra,rb,f,q,_,qi,_,qt,_,qc,_,_,_⟩ := second_union_owner_frame W hW o A T ta
  let u : Fin rb→Fin n := fun j=>q (triB j)
  have uj j : o (u j)=T := qt j
  have up i j (h : u i=u j) : i=j := by
    have J:=qi _ _ h
    have X := congrArg Fin.val J
    change ra+i.val=ra+j.val at X
    exact Fin.ext (by omega)
  have sub_dis i j : a.p i≠u j := by
    intro H
    have J := a.labels i
    rw [H,uj] at J
    exact ta _ J
  let p : Fin (a.r+rb)→Fin n := Fin.addCases a.p u
  have pinj := disjoint_owner_row_append_injective a.p u a.inj up sub_dis
  have PA i : o (p (Fin.castAdd rb i))=A (a.rho i) := by simpa only [p,Fin.addCases_left] using a.labels i
  have PT i : o (p (Fin.natAdd a.r i))=T := by simpa only [p,Fin.addCases_right] using uj i
  have piB t : CoordinateIndependent (fun j : Fin rb=>W t (p (Fin.natAdd a.r j))) := by
    simpa only [p,Fin.addCases_right] using independent_injective_owner_subframe (W t) (hW t) u up
  refine ⟨rb,u,pinj,PA,PT,fun t=>independent_injective_owner_subframe (W t) (hW t) p pinj,piB,?_⟩
  apply physical_two_pair_owner_mask o A B T p b.p
  · intro i l eq
    obtain ⟨j,E⟩ := a.covers i ⟨l,eq⟩
    exact ⟨j,by simpa only [p,Fin.addCases_left] using E⟩
  · intro i eq
    obtain ⟨j,E⟩ := qc i eq
    exact ⟨j,by simpa only [p,Fin.addCases_right,u] using E⟩
  · intro i l eq
    exact b.covers i ⟨l,eq⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
