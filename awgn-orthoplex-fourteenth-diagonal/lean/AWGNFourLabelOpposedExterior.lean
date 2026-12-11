import AWGNThreePlaneOpposedPairOrientation
import AWGNContainedFullCircuitReindex
import AWGNTwelfthMixedCircuitCanonicalSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

def FourLabelOpposedExterior {d f : Nat} (C : Fin 4→Fin d→R) (g : Fin 4→R)
    (y : Fin f→Fin d→R) (i j : Fin 4) : Prop :=
  g i=0 ∧ g j=0 ∧ ∃ c : R,0<c ∧ (∀ u,C i u+c*C j u=0) ∧
    (∀ q,q≠i→q≠j→dot (C i) (C q)=0 ∧ dot (C j) (C q)=0) ∧
    (∀ q,dot (C i) (y q)=0 ∧ dot (C j) (y q)=0)

def fourLabelWithFiniteIndex (f : Nat) (a : Fin 4) : Fin (3+(1+f)) :=
  ⟨a.val,by have h:=a.isLt;omega⟩

theorem fourLabelWithFiniteIndex_inj (f : Nat) : Function.Injective (fourLabelWithFiniteIndex f) :=
  fun _ _ e=>Fin.ext (congrArg (fun q : Fin (3+(1+f))=>q.val) e)

theorem four_label_short_circuit_oriented {d f : Nat}
    (C : Fin 4→Fin d→R) (g : Fin 4→R) (y : Fin f→Fin d→R)
    (V : Fin (3+(1+f))→Fin d→R) (w : Fin (3+(1+f))→R)
    (ev : ∀ a,V (fourLabelWithFiniteIndex f a)=C a)
    (ew : ∀ a,w (fourLabelWithFiniteIndex f a)=g a)
    (fy : ∀ a,V (Fin.natAdd 3 (Fin.natAdd 1 a))=y a)
    (fw : ∀ a,w (Fin.natAdd 3 (Fin.natAdd 1 a))=1)
    (I : Fin 2→Fin (3+(1+f))) (c : Fin 2→R) (ii : Function.Injective I)
    (iz : ∀ a,w (I a)=0) (cp : ∀ a,0<c a)
    (cz : coordinates (fun a=>V (I a)) c=(fun _=>0))
    (bi : ∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b))))
    (out : ∀ a,(∀ b,I b≠a)→∀ b,dot (V (I b)) (V a)=0) :
    ∃ i j : Fin 4,i.val<j.val ∧ FourLabelOpposedExterior C g y i j ∧
      (∀ a,I a=fourLabelWithFiniteIndex f i ∨ I a=fourLabelWithFiniteIndex f j) := by
  classical
  have small a : w a=0→a.val<4 := by
    refine Fin.addCases (motive:=fun a=>w a=0→a.val<4) ?_ ?_ a
    · intro a _
      have h:=a.isLt
      change a.val<4
      omega
    · intro a
      refine Fin.addCases (motive:=fun a=>w (Fin.natAdd 3 a)=0→(Fin.natAdd 3 a).val<4) ?_ ?_ a
      · intro a _
        have h:=a.isLt
        change 3+a.val<4
        omega
      · intro a h
        have z:=fw a
        grind only
  let J (a : Fin 2) : Fin 4 := ⟨(I a).val,small _ (iz a)⟩
  have Je a : fourLabelWithFiniteIndex f (J a)=I a := Fin.ext rfl
  have ne : (J 0).val≠(J 1).val := fun h=>(by decide : (0:Fin 2)≠1) (ii (Fin.ext h))
  have order : ∃ i j : Fin 4,i.val<j.val ∧ ∀ a,J a=i ∨ J a=j := by
    have dc (a : Fin 2) : a=0 ∨ a=1 := (by decide : ∀ a : Fin 2,a=0 ∨ a=1) a
    by_cases lt : (J 0).val<(J 1).val
    · exact ⟨J 0,J 1,lt,fun a=>(dc a).elim (fun h=>Or.inl (congrArg J h)) (fun h=>Or.inr (congrArg J h))⟩
    · exact ⟨J 1,J 0,by omega,fun a=>(dc a).elim (fun h=>Or.inr (congrArg J h)) (fun h=>Or.inl (congrArg J h))⟩
  obtain ⟨i,j,lt,mem⟩ := order
  let K : Fin 2→Fin (3+(1+f)) := Fin.cases (fourLabelWithFiniteIndex f i) (fun _=>fourLabelWithFiniteIndex f j)
  have inc a : ∃ t,K t=I a := by
    rcases mem a with h|h
    · exact ⟨0,(congrArg (fourLabelWithFiniteIndex f) h).symm.trans (Je a)⟩
    · exact ⟨1,(congrArg (fourLabelWithFiniteIndex f) h).symm.trans (Je a)⟩
  obtain ⟨cov,c',cp',cz',_⟩ := contained_full_circuit_reindex V I K ii inc c cp cz bi
  have w0 : w (K 0)=g i := ew i
  have w1 : w (K 1)=g j := ew j
  have V0 : V (K 0)=C i := ev i
  have V1 : V (K 1)=C j := ev j
  have wi : g i=0 := by obtain ⟨a,h⟩ := cov 0; simpa only [h,w0] using iz a
  have wj : g j=0 := by obtain ⟨a,h⟩ := cov 1; simpa only [h,w1] using iz a
  have cancel : PositivePairCancellation (C i) (C j) := by
    refine ⟨c' 0,c' 1,cp' 0,cp' 1,?_⟩
    intro a
    have h := congrFun cz' a
    rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
    change c' 0*V (K 0) a+c' 1*V (K 1) a=0 at h
    rwa [V0,V1] at h
  obtain ⟨r,rp,e⟩ := positive_pair_ratio cancel
  have exterior a (ah : ∀ t,K t≠a) t : dot (V (K t)) (V a)=0 := by
    obtain ⟨b,h⟩ := cov t
    have no u : I u≠a := by obtain ⟨m,h⟩ := inc u; exact fun s=>ah m (h.trans s)
    exact h ▸ out a no b
  refine ⟨i,j,lt,⟨wi,wj,r,rp,e,?_,?_⟩,?_⟩
  · intro q qi qj
    have ne t : K t≠fourLabelWithFiniteIndex f q := by
      refine Fin.cases (motive:=fun t=>K t≠fourLabelWithFiniteIndex f q) ?_ ?_ t
      · exact fun e=>qi ((fourLabelWithFiniteIndex_inj f e).symm)
      · exact fun _ e=>qj ((fourLabelWithFiniteIndex_inj f e).symm)
    exact ⟨by simpa only [V0,ev] using exterior _ ne 0,by simpa only [V1,ev] using exterior _ ne 1⟩
  · intro v
    let t := Fin.natAdd 3 (Fin.natAdd 1 v)
    have no a : K a≠t := by
      intro h
      obtain ⟨u,he⟩ := cov a
      have z:=iz u
      rw [he,h,fw] at z
      grind only
    exact ⟨by simpa only [V0,t,fy] using exterior _ no 0,by simpa only [V1,t,fy] using exterior _ no 1⟩
  · intro a
    rw [←Je a]
    rcases mem a with h|h
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (congrArg _ h)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
