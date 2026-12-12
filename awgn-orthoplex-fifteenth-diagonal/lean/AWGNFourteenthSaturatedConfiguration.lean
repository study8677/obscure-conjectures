import AWGNFourteenthSaturatedMacroAdvance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

section
variable {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
  {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
  {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
  (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)

structure SaturatedConfiguration (y : Fin f→Fin (n+7)→R) (b : Nat) where
  τ : Nat→Nat
  ts : StrictSteps τ
  M : Fin B.q→SaturatedMacroAt B P τ
  sep : ∀ i j,i≠j→∀ a b,(M i).A a≠(M j).A b
  fd : ∀ j i a,B.F j≠(M i).A a
  G : Fin b→Fin B.b
  Gi : Function.Injective G
  gd : ∀ d i a,B.D (G d)≠(M i).A a
  l : Nat
  dim : l+b=n+7
  N : Fin l→Fin (n+7)→R
  Ni : CoordinateIndependent N
  norm : ∀ x,(∀ a,dot (N a) x=0)↔((∀ a,dot (P.W0 a) x=0) ∧ ∀ i a,dot ((M i).E a) x=0)
  Nx : ∀ i a,dot (N a) (M i).x=0
  Ny : ∀ i a,dot (N a) (y i)=0
  Ng : ∀ i a,dot (N a) (v (B.D (G i)))=0

set_option maxHeartbeats 21000000 in
theorem SaturatedConfiguration.find_step {y : Fin f→Fin (n+7)→R} {b : Nat}
    (S : SaturatedConfiguration B P y b) (sp : ∀ t,0<s t)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (B.q+b) (fun D=>D∈base) Z B.F (B.q+f)) ∨
    ∃ (r : Nat) (i : Fin B.q) (D : Fin r→Fin b) (c : Fin r→R),
      1≤r ∧ r≤b ∧ (S.M i).w=0 ∧ Function.Injective D ∧ (∀ j,0<c j) ∧
      (S.M i).x=(fun j=> -(coordinates (fun z=>v (B.D (S.G (D z)))) c j)) ∧
      (∀ j,j≠i→dot (S.M i).x (S.M j).x=0 ∧ (∀ a,dot (v (B.D (S.G (D a)))) (S.M j).x=0)) ∧
      (∀ j,(∀ a,D a≠j)→dot (S.M i).x (v (B.D (S.G j)))=0 ∧
        (∀ a,dot (v (B.D (S.G (D a)))) (v (B.D (S.G j)))=0)) ∧
      (∀ j,dot (S.M i).x (y j)=0 ∧ (∀ a,dot (v (B.D (S.G (D a)))) (y j)=0)) := by
  classical
  let A := fun i=>(S.M i).A
  let ar := fun i=>(S.M i).a
  let D := fun a=>B.D (S.G a)
  let F := Fin.addCases (motive:=fun _=>CentroidBlock m) D B.F
  let good := fun D=>D∈base
  have dg d : D d∈base := B.dm (S.G d)
  have dj : Function.Injective D := fun _ _ e=>S.Gi (B.di e)
  have di : CoordinateIndependent (fun d=>v (D d)) := independent_injective_owner_subframe _ B.dd S.G S.Gi
  have df d f : D d≠B.F f := B.df (S.G d) f
  have fg i : good (F i) := Fin.addCases (motive:=fun i=>good (F i))
    (fun i=>by simpa only [F,Fin.addCases_left] using dg i)
    (fun i=>by simpa only [F,Fin.addCases_right] using B.fm i) i
  have fa i j : ∀ a,F i≠A j a := Fin.addCases (motive:=fun i=>∀ a,F i≠A j a)
    (fun i a=>by simpa only [F,Fin.addCases_left] using S.gd i j a)
    (fun i a=>by simpa only [F,Fin.addCases_right] using S.fd i j a) i
  have fi : Function.Injective F := fin_join_injective_disjoint _ _ dj B.fi df
  have cap t i j (ne : i≠j) : dot (Z (S.τ t) (F i)) (Z (S.τ t) (F j))≤K :=
    P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun e=>ne (fi e))
  have dn d : ∃ a,v (D d) a≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin b→R := fun a=>if a=d then 1 else 0
    have ze a : v (D d) a=0 := Classical.byContradiction (fun e=>no ⟨a,e⟩)
    have co a : finSum (fun j=>c j*v (D j) a)=0 := by
      have eq : (fun j=>c j*v (D j) a)=(fun _=>0) := by
        funext j
        by_cases hd : j=d
        · subst j;rw [ze,AwgnFieldToolkit.mul_zero]
        · simp only [c,hd,ite_false,AwgnFieldToolkit.zero_mul]
      rw [eq,AwgnFieldProjection.finSum_zero]
    have e := di c co d
    simp only [c,ite_true] at e
    grind only
  let limit := fun (z : Nat→R) (c : R) (h : RealConverges z c)=>limit_along_strict_steps z c h S.τ S.ts
  let α t i := (S.M i).α t
  rcases prepared_family_saturated_guard_step ar P.W Z P.o good s K P.S S.τ S.ts (fun t=>sp (S.τ t))
    A (fun i=>(S.M i).ag) S.sep α (fun t i=>(S.M i).ap t) (fun t i=>(S.M i).am t)
    (fun i=>(S.M i).prep) D B.F fg fa cap (fun i=>(S.M i).x) (fun i=>(S.M i).w)
    (fun i=>(S.M i).nonzero_of_weight_zero B P) y (fun i j=>limit _ _ (yl i j)) (fun d=>v (D d)) dn
    (fun d=>limit _ _ (B.dz (S.G d) ▸ P.iw _ (dg d))) (fun d j=>limit _ _ (P.iv _ (dg d) j))
    S.dim di S.N S.Ni S.Nx S.Ny S.Ng (fun i=>(S.M i).lw) (fun i=>(S.M i).lv)
    with edges|route
  · have ff t : (fun i=>Z (S.τ t) (F i))=Fin.addCases (fun i=>Z (S.τ t) (D i)) (fun i=>Z (S.τ t) (B.F i)) := by
      funext i
      exact Fin.addCases (motive:=fun i=>Z (S.τ t) (F i)=Fin.addCases (motive:=fun _=>Fin (n+7)→R)
        (fun i=>Z (S.τ t) (D i)) (fun i=>Z (S.τ t) (B.F i)) i)
        (fun _=>by simp only [F,Fin.addCases_left]) (fun _=>by simp only [F,Fin.addCases_right]) i
    change HasTargetDotEdges (B.q+f) (fun t=>Fin.addCases
      (fun i=>coordinates (fun a=>Z (S.τ t) (A i a)) (α t i)) (fun i=>Z (S.τ t) (F i))) at edges
    exact Or.inl (append_guard_family_sized_witness ar good Z B.F A D (fun i=>(S.M i).ag) dg
      S.gd dj S.sep (fun i a k=>Ne.symm (S.fd k i a)) df S.τ S.ts α
      (fun t i=>(S.M i).ap t) (fun t i=>(S.M i).am t) (by simpa only [ff] using edges))
  · exact Or.inr route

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
