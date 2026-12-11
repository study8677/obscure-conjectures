import AWGNOneMacroHistorySolveSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem prepared_single_merge_no_guards_terminalSevenResidual {m n f d e a : Nat}
    {base : List (CentroidBlock m)} {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R)
    (A : Fin a→CentroidBlock m) (ap : 0<a) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (fg : ∀ i,F i∈base) (fa : ∀ i j,F i≠A j) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (E : Fin e→Fin (n+7)→R) (ei : CoordinateIndependent E)
    (ew : ∀ i j,dot (W0 i) (E j)=0) (ey : ∀ i j,dot (E i) (y j)=0) (size : e+d=7)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (θ : Nat→Fin a→R) (tp : ∀ t i,0<θ t i) (tm : ∀ t,finSum (θ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*θ t j/θ t i) 0)
    (probe : ∀ t i,dot (E i) (orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t)
      (coordinates (fun j=>Z t (A j)) (θ t)))=0) :
    OneMacroTerminalSevenResidual base Z F ((1+f)-d) := by
  let good := fun D=>D∈base
  obtain ⟨k,p,loc,po,pi,co,_,hp⟩ := selected_union_owner_frame W fr.2.2.2.2.2.2.2.1 o A
    (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,Ω,x,wL,xL,_,xM,xW,xE,_pol,B,eq⟩ :=
    compact_prepared_merge_without_opponent W W0 WL Z o good s K H Q S G sp fr A ag
      (fun _ _ h=>ai h) p loc pi po co hp θ tp tm rate E v ω probe iw iv
  let Lσ := fun (u : Nat→R) (x : R) (h : RealConverges u x)=>limit_along_strict_steps u x h σ ss
  let U := fun t=>coordinates (fun i=>Z (σ t) (A i)) (θ (σ t))
  let P := fun t=>orthogonalResidual (fun i=>W (σ t) (B.p i)) (B.hp t) (U t)
  let P' := fun t=>orthogonalResidual (fun i=>W (σ t) (p i)) (hp (σ t)) (U t)
  have ZE : P=P' := funext eq
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  have qL : RealConverges q Ω := by dsimp only [q]; rw [ZE]; exact wL
  have xl j : RealConverges (fun t=>q t*P t j) (x j) := by dsimp only [q];rw [ZE];exact xL j
  let Head := joinVectors W0 E
  let V : Fin 0→Fin (n+7)→R := fun i=>Fin.elim0 i
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 ei ew
  have xN i : dot (Head i) x=0 := Fin.addCases (motive:=fun i=>dot (Head i) x=0)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using xW i)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using xE i) i
  have yN i j : dot (Head i) (y j)=0 := Fin.addCases (motive:=fun i=>dot (Head i) (y j)=0)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using geom.2.2 _ (fg j) _ (yl j) i)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using ey i j) i
  rcases one_macro_after_blend_terminal_or_supportSevenResidual (b:=0) (by omega) (fun t=>W (σ t)) Head HI
    (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K S A F fg fa (fun t=>θ (σ t)) B V
    (fun _ _ i=>Fin.elim0 i) (fun i=>Fin.elim0 i) x Ω y xM xN yN (fun _ i=>Fin.elim0 i)
    (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i j=>Lσ _ _ (yl i j)) qL xl with G₁|G₂|⟨_,c,_,_,⟨i,_⟩,_⟩
  · exact Or.inl ⟨⟨σ,ss,a,A,ap,ag,fa,(fun t=>θ (σ t)),(fun t i=>le_of_lt (tp (σ t) i)),(fun t=>tm (σ t)),G₁⟩⟩
  · exact Or.inr ⟨σ,ss,G₂⟩
  · exact Fin.elim0 i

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
