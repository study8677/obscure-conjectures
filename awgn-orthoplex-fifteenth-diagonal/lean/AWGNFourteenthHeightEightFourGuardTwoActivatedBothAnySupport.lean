import AWGNTwoHeadGuardCircuitWeightSplit
import AWGNFourteenthHeightEightSecondaryMixedAnySparesPair
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_four_guard_two_activated_both_heads_any_support {m n f h a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 2→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2)
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin (a+1)→Fin (2+(2+f))) (Ii : Function.Injective I) (c : Fin (a+1)→R) (cp : ∀ i,0<c i) :
    let p := (P.cov j).pk
    let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases (Fin.cases O.val (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun k=>v (B.D (l k))) y)
    let g : Fin (2+(2+f))→R := Fin.addCases (Fin.cases O.weight (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin 2=>0) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∃ i k,I i=Fin.natAdd 2 (Fin.castAdd f k)) →
    let w := extendRegularWeight I c
    0<w (Fin.castAdd (2+f) (0:Fin 2)) →
    0<w (Fin.castAdd (2+f) (1:Fin 2)) →
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro p V g Iz cz bas ort use w ap bp
  let X : Fin 2→Fin (n+7)→R := Fin.cases O.val (fun _ : Fin 1=>p.val)
  let G := fun k=>v (B.D (l k))
  let XX (j : Fin 2) := Fin.castAdd (2+f) j
  let GG (k : Fin 2) := Fin.natAdd 2 (Fin.castAdd f k)
  let FF (k : Fin f) := Fin.natAdd 2 (Fin.natAdd 2 k)
  have GI : CoordinateIndependent G := independent_injective_owner_subframe _ B.dd l (fun _ _ h=>li h)
  obtain ⟨w0,wf,wg,_h,_,wm,wo,wb⟩ := two_head_guard_circuit_weight_split X G y
    (Fin.cases O.weight (fun _ : Fin 1=>p.weight)) GI I Ii c cp Iz cz bas ort use
  have wa : (∀ j,0<w j ↔ ∃ i,I i=j) := (positive_circuit_weight_view V I Ii c cp cz bas ort).2.2.1
  obtain ⟨i0,k0,hit⟩ := use
  have kp : 0<w (GG k0) := (wa _).2 ⟨i0,hit⟩
  obtain ⟨b,e,be,_bp0,D,L,Di,Li,Dp,Lz,sep,join⟩ :=
    finite_guard_support_partition G (fun k=>w (GG k)) (fun k=>w0 (GG k)) ⟨k0,kp⟩
  let α := w (XX 0)
  let β := w (XX 1)
  let T : Fin (b+1)→Fin (2+(2+f)) := Fin.cases (XX 1) (fun k=>GG (D k))
  have Tv : (fun k=>V (T k))=Fin.cases p.val (fun k=>G (D k)) := by
    funext k
    refine Fin.cases (motive:=fun k=>V (T k)=Fin.cases p.val (fun k=>G (D k)) k) rfl ?_ k
    intro u
    simp only [T,V,GG,G,Fin.addCases_left,Fin.addCases_right,Fin.cases_succ]
  have Ti : Function.Injective T := by
    intro a b h
    revert h
    refine Fin.cases (motive:=fun a=>T a=T b→a=b) ?_ ?_ a
    · refine Fin.cases (motive:=fun b=>T 0=T b→0=b) (fun _=>rfl) ?_ b
      intro b h
      have e := congrArg Fin.val h
      change 1=2+(D b).val at e
      omega
    · intro a
      refine Fin.cases (motive:=fun b=>T a.succ=T b→a.succ=b) ?_ ?_ b
      · intro h
        have e := congrArg Fin.val h
        change 2+(D a).val=1 at e
        omega
      · intro b h
        have z := congrArg Fin.val h
        change 2+(D a).val=2+(D b).val at z
        exact congrArg Fin.succ (Di (Fin.ext (by omega)))
  have Tin k : 0<w (T k) := Fin.cases (motive:=fun k=>0<w (T k)) bp (fun i=>Dp i) k
  have sep0 k : T k≠XX 0 := by
    refine Fin.cases (motive:=fun k=>T k≠XX 0) ?_ ?_ k
    · exact fun e=>Nat.noConfusion (congrArg (fun j : Fin (2+(2+f))=>j.val) e)
    · intro k e
      have z := congrArg Fin.val e
      change 2+(D k).val=0 at z
      omega
  have DInd : CoordinateIndependent (Fin.cases p.val (fun k=>G (D k))) := Tv ▸ wb T Ti Tin _ ap sep0
  let gC := fun k=>w (GG (D k))/α
  have gCp k : 0<gC k := (dual_positive_quantities_nonzero _ _ (Dp k) ap).2.2.2
  have r' : 0<β/α := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
  have rel u : O.val u+(β/α)*p.val u+coordinates (fun k=>G (D k)) gC u=0 := by
    have eq : gC=(fun k=>(1/α)*w (GG (D k))) := funext (fun k=>by dsimp [gC];grind only)
    rw [eq,AwgnFieldProjection.coordinates_scale]
    have m : α*O.val u+β*p.val u+coordinates G (fun k=>w (GG k)) u=0 := wm u
    rw [join] at m
    have k := awgn_normalize_quad α β 1 0 (O.val u) (p.val u) (coordinates (fun k=>G (D k)) (fun k=>w (GG (D k))) u) 0 ap (by grind only)
    grind only
  have qy k : dot p.val (y k)=0 := by
    have h := wo (XX 1) (FF k) bp (wf k)
    simpa only [X,XX,FF,Fin.addCases_left,Fin.addCases_right,
      show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using h
  have ql k : dot p.val (G (L k))=0 := by
    have h := wo (XX 1) (GG (L k)) bp (Lz k)
    simpa only [X,XX,GG,V,G,Fin.addCases_left,Fin.addCases_right,
      show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using h
  have gy k i : dot (G (D k)) (y i)=0 := by
    have h := wo (GG (D k)) (FF i) (Dp k) (wf i)
    simpa only [GG,FF,V,G,Fin.addCases_left,Fin.addCases_right] using h
  have gl k i : dot (G (D k)) (G (L i))=0 := by
    have h := wo (GG (D k)) (GG (L i)) (Dp k) (Lz i)
    simpa only [GG,V,G,Fin.addCases_left,Fin.addCases_right] using h
  have pair : B.k j=1 := by have ip:=B.kpos i;have jp:=B.kpos j;omega
  exact H.height_eight_secondary_mixed_guards_with_any_spares_pair_terminal (by omega) pair (fun k=>l (D k))
    (fun _ _ E=>Di (li E)) (fun a k=>dl a (D k)) (fun a k=>cross a (D k))
    σ ss O (wg 0 ap) (wg 1 bp) _ r' gC gCp rel DInd (fun k=>l (L k)) (fun _ _ E=>Li (li E))
    (fun a k=>dl a (L k)) (fun a k E=>sep a k (li E)) (fun a k=>cross a (L k)) gl ql qy gy K0 sp yl

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
