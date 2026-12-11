import AWGNCenteredSimplexCalibration
import AWGNThreeBlockEntryRateAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)

set_option maxHeartbeats 12000000 in
theorem historical_two_centered_core_solve {a h b c d : Nat}
    (E : Fin h→Fin d→R) (A : Nat→Fin a→Fin d→R) (α : Nat→Fin a→R)
    (Cal : Nat→Fin h→Fin a→R) (κ : Nat→R)
    (B : Nat→Fin (b+1)→Fin d→R) (β IB : Nat→Fin (b+1)→R) (u : Nat→R) (up : ∀ t,0<u t)
    (C : Nat→Fin (c+1)→Fin d→R) (γ IC : Nat→Fin (c+1)→R) (w : Nat→R) (wp : ∀ t,0<w t)
    (vB : Fin (b+1)→Fin d→R) (vC : Fin (c+1)→Fin d→R) (x y z : Fin d→R) (r₀ q₀ : R)
    (NB : ∀ i,RealConverges (fun t=>IB t i/u t) 0) (NC : ∀ i,RealConverges (fun t=>IC t i/w t) 0)
    (LB : ∀ i j,RealConverges (fun t=>IB t i*B t i j) (vB i j))
    (LC : ∀ i j,RealConverges (fun t=>IC t i*C t i j) (vC i j))
    (mA : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (x j))
    (mB : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (y j))
    (mC : ∀ j,RealConverges (fun t=>w t*coordinates (C t) (γ t) j) (z j))
    (el : ∀ i j,RealConverges (fun t=>coordinates (A t) (Cal t i) j) (E i j))
    (opp : ∀ j,x j+r₀*y j+q₀*z j=0) :
    let P := joinVectors E (Fin.cases y (Fin.cases z
      (joinVectors (fun i : Fin b=>vB i.succ) (fun i : Fin c=>vC i.succ))))
    CoordinateIndependent P →
    ∃ J : Nat,∃ r q : Nat→R,∃ gA : Nat→Fin h→R,∃ gB : Nat→Fin (b+1)→R,∃ gC : Nat→Fin (c+1)→R,
      RealConverges r r₀ ∧ RealConverges q q₀ ∧
      (∀ i,RealConverges (fun t=>gA t i) 0) ∧ (∀ i,RealConverges (fun t=>gB t i) 0) ∧ (∀ i,RealConverges (fun t=>gC t i) 0) ∧
      let U := fun t j=>κ (t+J)*coordinates (A (t+J)) (α (t+J)) j+
        r t*u (t+J)*coordinates (B (t+J)) (β (t+J)) j+
        q t*w (t+J)*coordinates (C (t+J)) (γ (t+J)) j+
        coordinates (fun i=>coordinates (A (t+J)) (Cal (t+J) i)) (gA t) j+
        coordinates (simplexCenterColumns (B (t+J)) (β (t+J)) (IB (t+J))) (gB t) j+
        coordinates (simplexCenterColumns (C (t+J)) (γ (t+J)) (IC (t+J))) (gC t) j
      (∀ t i,dot (P i) (U t)=0) ∧ ∀ j,RealConverges (fun t=>U t j) 0 := by
  intro P PI
  let BA := fun t=>simplexCenterColumns (B t) (β t) (IB t)
  let CA := fun t=>simplexCenterColumns (C t) (γ t) (IC t)
  let A0 := fun t j=>κ t*coordinates (A t) (α t) j
  let B0 := fun t j=>u t*coordinates (B t) (β t) j
  let C0 := fun t j=>w t*coordinates (C t) (γ t) j
  let M : Nat→Fin (h+((b+c)+1+1))→Fin d→R := fun t=>joinVectors
    (fun i=>coordinates (A t) (Cal t i))
    (Fin.cases (B0 t) (Fin.cases (C0 t)
      (joinVectors (fun i : Fin b=>BA t i.succ) (fun i : Fin c=>CA t i.succ))))
  let g : Fin (h+((b+c)+1+1))→R := Fin.addCases (fun _=>0) (Fin.cases r₀ (Fin.cases q₀ (fun _=>0)))
  have bL := simplex_center_columns_keep_heavy_limits B β IB u vB y up NB LB mB
  have cL := simplex_center_columns_keep_heavy_limits C γ IC w vC z wp NC LC mC
  have ML i j : RealConverges (fun t=>M t i j) (P i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>M t i j) (P i j)) ?_ ?_ i
    · intro i;simpa only [M,P,joinVectors,Fin.addCases_left] using el i j
    · intro i
      refine Fin.cases (motive:=fun i=>RealConverges (fun t=>M t (Fin.natAdd h i) j) (P (Fin.natAdd h i) j)) ?_ ?_ i
      · simpa only [M,P,joinVectors,Fin.addCases_right,Fin.cases_zero] using mB j
      · intro i
        refine Fin.cases (motive:=fun i=>RealConverges (fun t=>M t (Fin.natAdd h i.succ) j) (P (Fin.natAdd h i.succ) j)) ?_ ?_ i
        · simpa only [M,P,joinVectors,Fin.addCases_right,Fin.cases_succ,Fin.cases_zero] using mC j
        · intro i
          refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>M t (Fin.natAdd h i.succ.succ) j) (P (Fin.natAdd h i.succ.succ) j)) ?_ ?_ i
          · intro i;simpa only [M,P,joinVectors,Fin.addCases_right,Fin.addCases_left,Fin.cases_succ] using bL i.succ j
          · intro i;simpa only [M,P,joinVectors,Fin.addCases_right,Fin.cases_succ] using cL i.succ j
  have rep : coordinates P g=(fun j=> -x j) := by
    funext j
    rw [coordinates,AwgnFieldProjection.finSum_partition (m:=h) (k:=(b+c)+1+1)]
    simp only [g,P,joinVectors,Fin.addCases_left,Fin.addCases_right,AwgnFieldToolkit.zero_mul,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ]
    change r₀*y j+(q₀*z j+finSum (fun i : Fin (b+c)=>0*joinVectors (fun i : Fin b=>vB i.succ) (fun i : Fin c=>vC i.succ) i j))= -x j
    simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    have ee:=opp j
    grind only
  obtain ⟨J,p,pl,p0,small⟩ := moving_independent_probe_cancel M P A0 x g PI ML mA rep
  let r := fun t=>p t (Fin.natAdd h (0:Fin ((b+c)+1+1)))
  let q := fun t=>p t (Fin.natAdd h (0:Fin ((b+c)+1)).succ)
  let gA := fun t i=>p t (Fin.castAdd ((b+c)+1+1) i)
  let gB : Nat→Fin (b+1)→R := fun t=>Fin.cases 0 (fun i=>p t (Fin.natAdd h (Fin.castAdd c i).succ.succ))
  let gC : Nat→Fin (c+1)→R := fun t=>Fin.cases 0 (fun i=>p t (Fin.natAdd h (Fin.natAdd b i).succ.succ))
  have rL : RealConverges r r₀ := by simpa only [r,g,Fin.addCases_right,Fin.cases_zero] using pl (Fin.natAdd h 0)
  have qL : RealConverges q q₀ := by simpa only [q,g,Fin.addCases_right,Fin.cases_succ,Fin.cases_zero] using pl (Fin.natAdd h (0:Fin ((b+c)+1)).succ)
  have aL i : RealConverges (fun t=>gA t i) 0 := by simpa only [gA,g,Fin.addCases_left] using pl (Fin.castAdd ((b+c)+1+1) i)
  have gBL i : RealConverges (fun t=>gB t i) 0 := Fin.cases (motive:=fun i=>RealConverges (fun t=>gB t i) 0)
    (limit_const 0) (fun i=>by simpa only [gB,g,Fin.addCases_right,Fin.cases_succ] using pl (Fin.natAdd h (Fin.castAdd c i).succ.succ)) i
  have gCL i : RealConverges (fun t=>gC t i) 0 := Fin.cases (motive:=fun i=>RealConverges (fun t=>gC t i) 0)
    (limit_const 0) (fun i=>by simpa only [gC,g,Fin.addCases_right,Fin.cases_succ] using pl (Fin.natAdd h (Fin.natAdd b i).succ.succ)) i
  refine ⟨J,r,q,gA,gB,gC,rL,qL,aL,gBL,gCL,?_⟩
  intro U
  have eq t : U t=(fun j=>A0 (t+J) j+coordinates (M (t+J)) (p t) j) := by
    funext j
    simp only [U,A0,M,coordinates,BA,CA,r,q,gA,gB,gC,B0,C0,joinVectors,
      AwgnFieldProjection.finSum_partition (m:=h) (k:=((b+c)+1+1)),
      Fin.addCases_left,Fin.addCases_right]
    let UBC : Fin ((b+c)+1+1)→R := fun i=>p t (Fin.natAdd h i)*
      Fin.cases (B0 (t+J)) (Fin.cases (C0 (t+J))
        (joinVectors (fun i : Fin b=>BA (t+J) i.succ) (fun i : Fin c=>CA (t+J) i.succ))) i j
    have split : finSum UBC=UBC 0+UBC (0 : Fin ((b+c)+1)).succ+
        finSum (fun i : Fin b=>UBC (Fin.castAdd c i).succ.succ)+
        finSum (fun i : Fin c=>UBC (Fin.natAdd b i).succ.succ) := by
      rw [AwgnFieldProjection.finSum_succ UBC,AwgnFieldProjection.finSum_succ (fun i=>UBC i.succ),
        AwgnFieldProjection.finSum_partition (m:=b) (k:=c)]
      grind only
    have sb : finSum (fun i=>Fin.cases 0 (fun i=>p t (Fin.natAdd h (Fin.castAdd c i).succ.succ)) i*
        simplexCenterColumns (B (t+J)) (β (t+J)) (IB (t+J)) i j)=
        finSum (fun i : Fin b=>UBC (Fin.castAdd c i).succ.succ) := by
      rw [AwgnFieldProjection.finSum_succ]
      simp only [UBC,BA,Fin.cases_zero,Fin.cases_succ,joinVectors,Fin.addCases_left,
        AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
    have sc : finSum (fun i=>Fin.cases 0 (fun i=>p t (Fin.natAdd h (Fin.natAdd b i).succ.succ)) i*
        simplexCenterColumns (C (t+J)) (γ (t+J)) (IC (t+J)) i j)=
        finSum (fun i : Fin c=>UBC (Fin.natAdd b i).succ.succ) := by
      rw [AwgnFieldProjection.finSum_succ]
      simp only [UBC,CA,Fin.cases_zero,Fin.cases_succ,joinVectors,Fin.addCases_right,
        AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
    rw [sb,sc]
    change _ = _ + (_ + finSum UBC)
    rw [split]
    simp only [UBC,B0,C0,coordinates,Fin.cases_zero,Fin.cases_succ]
    grind only
  exact ⟨fun t i=>by rw [eq];exact p0 t i,fun j=>by simpa only [eq] using small j⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
