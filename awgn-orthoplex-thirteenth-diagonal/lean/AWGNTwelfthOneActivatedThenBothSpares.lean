import AWGNTwoHeadGuardCircuitWeightSplit
import AWGNTwelfthSomeGuardsSecondaryMixedAll
import AWGNTwelfthOneActivatedSecondAllGuardsSingleHead

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem LowSomeGuardsInitialActivationSixResidual.one_activated_then_both_spares {m n f h a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+6)→R}
    (H : LowSomeGuardsInitialActivationSixResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin (a+1)→Fin (2+(2+f))) (Ii : Function.Injective I) (c : Fin (a+1)→R) (cp : ∀ i,0<c i) (hi : a≤3) :
    let p := (P.cov j).pk
    let V : Fin (2+(2+f))→Fin (n+6)→R := Fin.addCases (Fin.cases O.val (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun k=>v (B.D (l k))) y)
    let g : Fin (2+(2+f))→R := Fin.addCases (Fin.cases O.weight (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin 2=>0) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (a=3→∀ u,y u=(fun _=>0)) →
    (∀ k,∃ i,I i=Fin.natAdd 2 (Fin.castAdd f k)) →
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSixResidual base Z B.F (f+1) := by
  intro p V g Iz cz bas ort yz use
  let X : Fin 2→Fin (n+6)→R := Fin.cases O.val (fun _ : Fin 1=>p.val)
  let G := fun k=>v (B.D (l k))
  let w := extendRegularWeight I c
  let XX (j : Fin 2) := Fin.castAdd (2+f) j
  let GG (k : Fin 2) := Fin.natAdd 2 (Fin.castAdd f k)
  let FF (k : Fin f) := Fin.natAdd 2 (Fin.natAdd 2 k)
  have GI : CoordinateIndependent G := independent_injective_owner_subframe _ B.dd l (fun _ _ h=>li h)
  obtain ⟨w0,wf,wg,whead,_,wm,wo,wb⟩ := two_head_guard_circuit_weight_split X G y
    (Fin.cases O.weight (fun _ : Fin 1=>p.weight)) GI I Ii c cp Iz cz bas ort
    (let ⟨i,e⟩ := use 0; ⟨i,0,e⟩)
  have wa : (∀ j,0<w j ↔ ∃ i,I i=j) := (positive_circuit_weight_view V I Ii c cp cz bas ort).2.2.1
  have pp k : 0<w (GG k) := (wa _).2 (use k)
  have gD k : V (GG k)=G k := by simp only [V,GG,G,Fin.addCases_left,Fin.addCases_right]
  have gF k : V (FF k)=y k := by simp only [V,FF,Fin.addCases_right]
  have gX0 : V (XX 0)=O.val := rfl
  have gX1 : V (XX 1)=p.val := rfl
  have oy k f : dot (G k) (y f)=0 := by
    have h : dot (V (GG k)) (V (FF f))=0 := wo (GG k) (FF f) (pp k) (wf f)
    rwa [gD,gF] at h
  have oj (z : w (XX 1)=0) k : dot (G k) p.val=0 := by
    have h : dot (V (GG k)) (V (XX 1))=0 := wo (GG k) (XX 1) (pp k) z
    rwa [gD,gX1] at h
  let α := w (XX 0)
  let β := w (XX 1)
  by_cases both : 0<α ∧ 0<β
  · let F0 : Fin 4→Fin (2+(2+f)) := Fin.addCases (motive:=fun _=>Fin (2+(2+f))) XX GG
    have pos k : 0<w (F0 k) :=
      Fin.addCases (m:=2) (n:=2) (motive:=fun k=>0<w (F0 k))
        (fun j=>Fin.cases (motive:=fun j=>0<w (F0 (Fin.castAdd 2 j)))
          (by simpa only [F0,Fin.addCases_left] using both.1)
          (fun j=>by rw [Subsingleton.elim j 0];simpa only [F0,Fin.addCases_left,show (0:Fin 1).succ=(1:Fin 2) from rfl] using both.2) j)
        (fun k=>by simpa only [F0,Fin.addCases_right] using pp k) k
    have eq k : (F0 k).val=k.val := by
      refine Fin.addCases (m:=2) (n:=2) (motive:=fun k=>(F0 k).val=k.val) ?_ ?_ k
      · intro j;simp only [F0,XX,Fin.addCases_left,Fin.val_castAdd]
      · intro j;simp only [F0,GG,Fin.addCases_right,Fin.val_natAdd,Fin.val_castAdd]
    have cov k := (wa _).1 (pos k)
    let pick k := Classical.choose (cov k)
    have pe k : I (pick k)=F0 k := Classical.choose_spec (cov k)
    have pi : Function.Injective pick := by
      intro a b h
      apply Fin.ext
      have e := congrArg (fun j=> (I j).val) h
      rw [pe,pe,eq,eq] at e
      exact e
    have big := fin_injective_length_le pick pi
    have a3 : a=3 := by omega
    let T : Fin 3→Fin (2+(2+f)) := Fin.cases (XX 1) GG
    have Tv : (fun k=>V (T k))=Fin.cases p.val G := by
      funext k
      exact Fin.cases (motive:=fun k=>V (T k)=Fin.cases p.val G k) gX1 (fun u=>gD u) k
    have Tval k : (T k).val=k.val+1 := by
      refine Fin.cases (motive:=fun k=>(T k).val=k.val+1) rfl ?_ k
      intro k;simp only [T,GG,Fin.cases_succ,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ];omega
    have Ti : Function.Injective T := by
      intro a b h;apply Fin.ext
      have e := congrArg Fin.val h
      rw [Tval,Tval] at e
      omega
    have Tin k : 0<w (T k) := Fin.cases (motive:=fun k=>0<w (T k)) both.2 (fun i=>pp i) k
    have sep k : T k≠XX 0 := by
      intro e
      have h := congrArg Fin.val e
      rw [Tval] at h
      change k.val+1=0 at h
      omega
    have DInd : CoordinateIndependent (Fin.cases p.val G) := Tv ▸ wb T Ti Tin _ both.1 sep
    let gC := fun k=>w (GG k)/α
    have gCp k : 0<gC k := (dual_positive_quantities_nonzero _ _ (pp k) both.1).2.2.2
    have r' : 0<β/α := (dual_positive_quantities_nonzero _ _ both.2 both.1).2.2.2
    have rel u : O.val u+(β/α)*p.val u+coordinates G gC u=0 := by
      have eq : gC=(fun k=>(1/α)*w (GG k)) := funext (fun k=>by dsimp [gC];grind only)
      rw [eq,AwgnFieldProjection.coordinates_scale]
      have m : α*O.val u+β*p.val u+coordinates G (fun k=>w (GG k)) u=0 := wm u
      have k := awgn_normalize_quad α β 1 0 (O.val u) (p.val u) (coordinates G (fun k=>w (GG k)) u) 0 both.1 (by grind only)
      grind only
    have pair : B.k j=1 := by have x:=B.kpos i;have y:=B.kpos j;omega
    exact Or.inr (H.secondary_mixed_all_guards_terminal (by omega) pair l li dl cross σ ss O (wg 0 both.1)
      (wg 1 both.2) _ r' gC gCp rel DInd K0 sp yl (yz a3))
  · have one : (0<α ∧ β=0) ∨ (α=0 ∧ 0<β) := by
      have a0 := w0 (XX 0)
      have b0 := w0 (XX 1)
      change 0≤α at a0
      change 0≤β at b0
      change 0<α ∨ 0<β at whead
      grind only
    exact H.one_activated_second_all_guards_single_head l li dl cross rank ij iz r rp relA σ ss O α β one
      (fun k=>w (GG k)) pp wm (wg 0) (wg 1) oj oy K0 sp yl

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
