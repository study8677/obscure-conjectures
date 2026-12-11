import AWGNFourteenthSaturatedConfiguration
import AWGNFiniteGuardRemainder

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

section
variable {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
  {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
  {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
  (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)

set_option maxHeartbeats 25500000 in
theorem SaturatedConfiguration.transition {y : Fin f→Fin (n+7)→R} {b : Nat}
    (S : SaturatedConfiguration B P y b) (K0 : 0≤K) (sp : ∀ t,0<s t)
    {r : Nat} (rpos : 1≤r) (i : Fin B.q) (D : Fin r→Fin b) (Di : Function.Injective D)
    (wz : (S.M i).w=0) (c : Fin r→R) (cp : ∀ a,0<c a)
    (opp : (S.M i).x=(fun j=> -(coordinates (fun z=>v (B.D (S.G (D z)))) c j)))
    (extC : ∀ j,j≠i→∀ a,dot (v (B.D (S.G (D a)))) (S.M j).x=0)
    (extG : ∀ j,(∀ a,D a≠j)→∀ a,dot (v (B.D (S.G (D a)))) (v (B.D (S.G j)))=0)
    (extY : ∀ j a,dot (v (B.D (S.G (D a)))) (y j)=0) :
    ∃ b',b'<b ∧ Nonempty (SaturatedConfiguration B P y b') := by
  classical
  let Q d := B.D (S.G (D d))
  let E d := v (Q d)
  have dd : Function.Injective (fun d=>S.G (D d)) := fun _ _ h=>Di (S.Gi h)
  have ei : CoordinateIndependent E := independent_injective_owner_subframe _ B.dd (fun d=>S.G (D d)) dd
  have eg a d : dot ((S.M i).E a) (E d)=0 := ((S.norm (E d)).1 (S.Ng (D d))).2 i a
  obtain ⟨κ,ks,O,own,probe,cross⟩ := (S.M i).attach B P S.ts K0 sp (fun d=>S.G (D d)) dd
    (fun d a=>S.gd (D d) i a) eg c cp wz opp
  obtain ⟨b',G',card,Gi',dis,_⟩ := finite_guard_remainder D Di
  let G j := S.G (G' j)
  have gi : Function.Injective G := fun _ _ h=>Gi' (S.Gi h)
  let M' (j : Fin B.q) : SaturatedMacroAt B P (fun t=>S.τ (κ t)) :=
    if j=i then O else (S.M j).along B P κ ks
  have stepI : M' i=O := by simp only [M',ite_eq_left rfl]
  have stepJ j (ne : j≠i) : M' j=(S.M j).along B P κ ks := by simp only [M',ite_eq_right ne]
  have far j (ne : j≠i) a z : (S.M j).A a≠O.A z :=
    ((own ((S.M j).A a)).2 ⟨S.sep j i ne a,fun d=>Ne.symm (S.gd (D d) j a)⟩) z
  have sep j k (ne : j≠k) : ∀ a b,(M' j).A a≠(M' k).A b := by
    by_cases ji : j=i
    · subst j
      rw [stepI,stepJ k (Ne.symm ne)]
      exact fun a b=>Ne.symm (far k (Ne.symm ne) b a)
    · by_cases ki : k=i
      · subst k
        rw [stepJ j ji,stepI]
        exact far j ji
      · rw [stepJ j ji,stepJ k ki]
        exact S.sep j k ne
  have fd f j : ∀ a,B.F f≠(M' j).A a := by
    by_cases ji : j=i
    · subst j
      rw [stepI]
      exact (own _).2 ⟨S.fd f i,fun d=>Ne.symm (B.df (S.G (D d)) f)⟩
    · rw [stepJ j ji]
      exact S.fd f j
  have gd d j : ∀ a,B.D (G d)≠(M' j).A a := by
    by_cases ji : j=i
    · subst j
      rw [stepI]
      exact (own _).2 ⟨S.gd (G' d) i,fun z e=>dis z d (S.Gi (B.di e.symm))⟩
    · rw [stepJ j ji]
      exact S.gd (G' d) j
  let N := joinVectors S.N E
  have nE a j : dot (S.N a) (E j)=0 := S.Ng (D j) a
  have ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ S.Ni ei nE
  have nm x : (∀ a,dot (N a) x=0)↔((∀ a,dot (P.W0 a) x=0) ∧ ∀ j a,dot ((M' j).E a) x=0) := by
    rw [saturated_join_probe_orth_iff, S.norm]
    constructor
    · rintro ⟨⟨w,old⟩,g⟩
      refine ⟨w,fun j=>?_⟩
      by_cases ji : j=i
      · subst j
        rw [stepI]
        exact (probe x).2 ⟨old i,g⟩
      · rw [stepJ j ji]
        exact old j
    · rintro ⟨w,h⟩
      have nx : ∀ a,dot (O.E a) x=0 := by
        have eq := h i
        rw [stepI] at eq
        exact eq
      have k := (probe x).1 nx
      refine ⟨⟨w,fun j=>?_⟩,k.2⟩
      by_cases ji : j=i
      · subst j
        exact k.1
      · have e := h j
        rw [stepJ j ji] at e
        exact e
  have nx j : ∀ a,dot (N a) (M' j).x=0 := by
    by_cases ji : j=i
    · subst j
      rw [stepI]
      have p := (probe O.x).1 O.xe
      have o k : ∀ a,dot ((S.M k).E a) O.x=0 := by
        by_cases ki : k=i
        · subst k
          exact p.1
        · exact cross (S.M k) (far k ki)
      exact (saturated_join_probe_orth_iff S.N E O.x).2 ⟨(S.norm O.x).2 ⟨O.xw,o⟩,p.2⟩
    · rw [stepJ j ji]
      exact (saturated_join_probe_orth_iff S.N E (S.M j).x).2 ⟨S.Nx j,extC j ji⟩
  have ny j : ∀ a,dot (N a) (y j)=0 :=
    (saturated_join_probe_orth_iff S.N E (y j)).2 ⟨S.Ny j,extY j⟩
  have ng j : ∀ a,dot (N a) (v (B.D (G j)))=0 :=
    (saturated_join_probe_orth_iff S.N E (v (B.D (G j)))).2
      ⟨S.Ng (G' j),extG (G' j) (fun d=>dis d j)⟩
  exact ⟨b',by omega,⟨⟨(fun t=>S.τ (κ t)),strict_steps_compose_sequences S.τ κ S.ts ks,
    M',sep,fd,G,gi,gd,S.l+r,(by have h:=S.dim;omega),N,ni,nm,nx,ny,ng⟩⟩⟩

set_option maxHeartbeats 24000000 in
theorem SaturatedConfiguration.complete {y : Fin f→Fin (n+7)→R} {b : Nat}
    (S : SaturatedConfiguration B P y b) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    ∃ a : Nat,Nonempty (DependentSizedSubtargetWitness (B.q+a) (fun D=>D∈base) Z B.F (B.q+f)) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rcases S.find_step B P sp yl with win|⟨r,i,D,c,lo,_,wz,di,cp,opp,xc,xg,xy⟩
    · exact ⟨b,win⟩
    · obtain ⟨b',lt,⟨S'⟩⟩ := S.transition B P K0 sp lo i D di wz c cp opp
        (fun j hj=>(xc j hj).2) (fun j hj=>(xg j hj).2) (fun j=>(xy j).2)
      exact ih b' lt S'

end

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
