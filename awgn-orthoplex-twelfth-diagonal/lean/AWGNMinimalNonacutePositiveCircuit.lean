import AWGNWeightedSpanningHeavyFamilyFour
import AWGNActiveSupportHasTwo
import AWGNNonacutePositiveDependenceSupport
import AWGNOmitFamilyIndex
import AWGNFixedNormalCompressionGeneral

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

theorem least_natural_witness (p : Nat→Prop) (a : Nat) (ha : p a) :
    ∃ b,b≤a ∧ p b ∧ ∀ c,c<b→¬p c := by
  classical
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases smaller : ∃ c,c<a ∧ p c
    · obtain ⟨c,lt,hc⟩ := smaller
      obtain ⟨b,le,hb,least⟩ := ih c lt hc
      exact ⟨b,by omega,hb,least⟩
    · exact ⟨a,by omega,ha,fun c lt h=>smaller ⟨c,lt,h⟩⟩

set_option maxHeartbeats 8000000 in
theorem minimal_nonacute_positive_circuit {m d : Nat}
    (X : Fin m→Fin d→R) (nz : ∀ i,∃ j,X i j≠0)
    (off : ∀ i j,i≠j→dot (X i) (X j)≤0) (dep : ¬CoordinateIndependent X) :
    ∃ (a : Nat) (I : Fin (a+1)→Fin m) (c : Fin (a+1)→R),
      1≤a ∧ Function.Injective I ∧ (∀ i,0<c i) ∧ coordinates (fun i=>X (I i)) c=(fun _=>0) ∧
      (∀ i,CoordinateIndependent (fun j=>X (I (omitFamilyIndex i j)))) := by
  let Q := fun n=>∃ I : Fin n→Fin m,Function.Injective I ∧ ¬CoordinateIndependent (fun i=>X (I i))
  obtain ⟨b,_,⟨I,Ii,Id⟩,least⟩ := least_natural_witness Q m ⟨id,fun _ _ h=>h,dep⟩
  have ne : b≠0 := by
    intro z
    subst b
    exact Id (fun _ _ i=>Fin.elim0 i)
  let A := fun i=>X (I i)
  obtain ⟨w,w0,wp,wz,orth,_⟩ := dependent_nonacute_has_positive_support A
    (fun i j ne=>off _ _ (fun e=>ne (Ii e))) Id
  obtain ⟨a,k,s,n,take,stay,ti,si,tp,sz,ds,zer,cross⟩ :=
    partition_nonzero_dependence_into_at_least_two A (fun i=>nz (I i)) w w0 wp wz orth
  have sub : Q a := by
    refine ⟨fun i=>I (take i),fun i j e=>ti (Ii e),?_⟩
    intro I0
    let z : Fin a := ⟨0,by omega⟩
    have H := I0 (fun i=>w (take i)) (fun j=>congrFun zer j) z
    have J := tp z
    grind only
  have eq : a=b := by
    apply Classical.byContradiction
    intro e
    exact least a (by omega) sub
  let r := b-1
  have l : r+1=a := by omega
  let K := fun i : Fin (r+1)=>I (take (Fin.cast l i))
  let c := fun i : Fin (r+1)=>w (take (Fin.cast l i))
  have ki : Function.Injective K := fun i j e=>Fin.ext (congrArg (fun u : Fin a=>u.val) (ti (Ii e)))
  refine ⟨r,K,c,by omega,ki,(fun i=>tp (Fin.cast l i)),?_,?_⟩
  · funext j
    change AwgnFieldProjection.finSum (fun i=>w (take (Fin.cast l i))*A (take (Fin.cast l i)) j)=0
    exact (cast_fin_sum l (fun i=>w (take i)*A (take i) j)).trans (congrFun zer j)
  · intro i
    apply Classical.byContradiction
    intro H
    apply least r (by omega)
    exact ⟨fun j=>K (omitFamilyIndex i j),fun a b e=>omitFamilyIndex_inj i (ki e),H⟩

theorem minimal_nonacute_positive_circuit_in_normal_codim_three {m n : Nat}
    (W : Fin n→Fin (n+3)→R) (WI : CoordinateIndependent W)
    (X : Fin m→Fin (n+3)→R) (xn : ∀ i j,dot (W j) (X i)=0)
    (nz : ∀ i,∃ j,X i j≠0)
    (off : ∀ i j,i≠j→dot (X i) (X j)≤0) (dep : ¬CoordinateIndependent X) :
    ∃ (a : Nat) (I : Fin (a+1)→Fin m) (c : Fin (a+1)→R),
      1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,0<c i) ∧ coordinates (fun i=>X (I i)) c=(fun _=>0) ∧
      (∀ i,CoordinateIndependent (fun j=>X (I (omitFamilyIndex i j)))) := by
  obtain ⟨a,I,c,lo,ii,cp,cz,base⟩ := minimal_nonacute_positive_circuit X nz off dep
  obtain ⟨Q,_,ind⟩ := fixed_normal_subspace_dot_compression (d:=3) W WI
  have hi := ind (fun j=>X (I (omitFamilyIndex 0 j))) (fun i j=>xn _ _) (base 0)
  exact ⟨a,I,c,lo,AwgnFieldProjection.ambient_dimension_bound _ hi,ii,cp,cz,base⟩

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
