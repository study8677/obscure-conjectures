import AWGNOneMacroHistoryStepSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem OneMacroHistoryStateSevenResidual.terminal_or_advance {m n f d b : Nat}
    {base : List (CentroidBlock m)} {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    (L : OneMacroHistoryStateSevenResidual base W W0 Z o s K H Q S G fr ω v F y d b)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fg : ∀ i,F i∈base) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    OneMacroTerminalSevenResidual base Z F ((1+f)-d) ∨
      ∃ k : Nat,k<b ∧ Nonempty (OneMacroHistoryStateSevenResidual base W W0 Z o s K H Q S G fr ω v F y d k) := by
  let M := L.stage
  let good := fun D=>D∈base
  let Wρ := fun t=>W (M.σ t)
  let Zρ := fun t=>Z (M.σ t)
  let sρ := fun t=>s (M.σ t)
  let frρ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G M.σ M.ss fr
  let Lρ := fun (u : Nat→R) (x : R) (h : RealConverges u x)=>limit_along_strict_steps u x h M.σ M.ss
  obtain ⟨k,p,loc,po,pi,co,_,hp⟩ := selected_union_owner_frame Wρ frρ.2.2.2.2.2.2.2.1 o L.A
    (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,B,eq⟩ :=
    compact_prepared_merge_without_opponent Wρ W0 (fun i j=>Lρ _ _ (WL i j)) Zρ o good sρ
      K H Q S G (fun t=>sp (M.σ t)) frρ L.A L.ag (fun _ _ h=>L.ai h) p loc pi po co hp
      M.θ M.tp M.tm M.rate L.E v ω M.probe (fun D dg=>Lρ _ _ (iw D dg)) (fun D dg j=>Lρ _ _ (iv D dg j))
  let ρ := fun t=>M.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences M.σ σ M.ss ss
  let Lσ := fun (u : Nat→R) (x : R) (h : RealConverges u x)=>limit_along_strict_steps u x h ρ rs
  let U := fun t=>coordinates (fun i=>Z (ρ t) (L.A i)) (M.θ (σ t))
  let P := fun t=>orthogonalResidual (fun i=>W (ρ t) (B.p i)) (B.hp t) (U t)
  let P' := fun t=>orthogonalResidual (fun i=>Wρ (σ t) (p i)) (hp (σ t)) (U t)
  have ZE : P=P' := funext eq
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  have qL : RealConverges q Ω := by dsimp only [q]; rw [ZE]; exact wL
  have xl j : RealConverges (fun t=>q t*P t j) (x j) := by dsimp only [q];rw [ZE];exact xL j
  let normal := fun t=>orthogonalResidual (W (ρ t)) (fr.2.2.2.2.2.2.2.1 (ρ t)) (U t)
  have xg j : RealConverges (fun t=>q t*normal t j) (x j) := by dsimp only [q];rw [ZE];exact xG j
  let Head := joinVectors W0 L.E
  let V := fun i=>v (L.D i)
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 L.ei L.ew
  have xN i : dot (Head i) x=0 := Fin.addCases (motive:=fun i=>dot (Head i) x=0)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using xW i)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using xE i) i
  have yN i j : dot (Head i) (y j)=0 := Fin.addCases (motive:=fun i=>dot (Head i) (y j)=0)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using geom.2.2 _ (fg j) _ (yl j) i)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using L.ey i j) i
  have VN i j : dot (Head i) (V j)=0 := Fin.addCases (motive:=fun i=>dot (Head i) (V j)=0)
    (fun i=>by
      have H := geom.2.1 _ (L.dg j) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (iv _ (L.dg j)) i
      simpa only [Head,joinVectors,Fin.addCases_left] using H)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using L.ed i j) i
  have yPol i j : dot (V i) (y j)≤0 := projected_polar_from_diverging_anchor
    (fun t=>Z t (L.D i)) (fun t=>Z t (F j)) (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (L.D i)) 0) _ _ K
    (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [L.dz] using iw _ (L.dg i))
    (iv _ (L.dg i)) (yl j) (fun t=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (L.dg i) (fg j) (L.df i j))
  rcases one_macro_after_blend_terminal_or_supportSevenResidual L.size (fun t=>W (ρ t)) Head HI (fun t=>Z (ρ t)) o good
    (fun t=>s (ρ t)) K S L.A F fg L.fa (fun t=>M.θ (σ t)) B V L.vi L.off x Ω y xM xN yN VN
    (fun i=>pol _ (L.dg i) (L.da i) (L.dz i)) yPol (fun i j=>Lσ _ _ (yl i j)) qL xl with G₁|G₂|⟨O,c,c0,rep,act,sep,perp⟩
  · exact Or.inl (Or.inl ⟨⟨ρ,rs,L.a,L.A,L.ap,L.ag,L.fa,(fun t=>M.θ (σ t)),
      (fun t i=>le_of_lt (M.tp (σ t) i)),(fun t=>M.tm (σ t)),G₁⟩⟩)
  · exact Or.inl (Or.inr ⟨ρ,rs,G₂⟩)
  · have xnz : ∃ j,x j≠0 := by
      apply Classical.byContradiction
      intro H
      have e : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      have C : coordSize (fun _ : Fin (n+7)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
      rw [e,O,C] at xM
      grind only
    exact Or.inr (L.advance WL iv iw K0 sp σ ss B x xnz c c0 act rep sep perp (O ▸ qL) xl xg)

set_option maxHeartbeats 6000000 in
theorem OneMacroHistoryStateSevenResidual.solve {m n f d : Nat}
    {base : List (CentroidBlock m)} {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fg : ∀ i,F i∈base) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (b : Nat) (L : OneMacroHistoryStateSevenResidual base W W0 Z o s K H Q S G fr ω v F y d b) :
    OneMacroTerminalSevenResidual base Z F ((1+f)-d) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rcases L.terminal_or_advance WL iv iw K0 sp fg yl with done|⟨k,less,⟨next⟩⟩
    · exact done
    · exact ih k less next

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
