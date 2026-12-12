import AWGNFourteenthHeightEightFullCircuitCompactPrefix
import AWGNFourteenthHeightEightThreeTailFullProbe
import AWGNFourteenthThreePairsTwoGuardFamilyInputs

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

set_option maxHeartbeats 25000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_pairs_two_guard_full_circuit_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=2) (hh : h=8) (pp : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 5→Fin (B.q+(B.b+f))) (c : Fin 5→R),
      Function.Injective I → (∀ i,g (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
      OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro V g I c Ii Iz cp cz bas ort
  have hs : B.q+B.b=5 := by omega
  have ha : B.a=3 := by have e:=B.height_count;omega
  have le : 5≤B.q+(B.b+f) := by omega
  let H := fun i : Fin 5=>V (Fin.castLE le i)
  let E := fun i : Fin 4=>H i.succ
  obtain ⟨zero,cover,w,wp,wz,wi⟩ := B.height_eight_full_circuit_compact_prefix hs P y I c Ii Iz cp cz bas
  have coverOff (l : Fin f) i : I i≠Fin.natAdd B.q (Fin.natAdd B.b l) := by
    intro e
    have h := Iz i
    rw [e] at h
    simp only [g,Fin.addCases_right] at h
    grind only
  have ey i j : dot (E i) (y j)=0 := by
    obtain ⟨k,eq⟩ := cover i.succ
    have z := ort (Fin.natAdd B.q (Fin.natAdd B.b j)) (coverOff j) k
    simpa only [E,H,eq,V,Fin.addCases_right] using z
  have pz (i : Fin B.q) : (P.cov i).pk.weight=0 := by
    let j : Fin 5 := ⟨i.val,by have p:=i.isLt;omega⟩
    have z : Fin.castLE le j=Fin.castAdd (B.b+f) i := Fin.ext rfl
    simpa only [z,g,Fin.addCases_left] using zero j
  obtain ⟨C,P',cg,ci,cd,fa,eqhead,get⟩ := B.three_pairs_two_guard_family_inputs hq hb pp P K0 pz
  let Chead k := (P' k).prepare.head
  have headEq : Chead=H := by
    funext k
    refine Fin.addCases (m:=3) (n:=2) (motive:=fun k=>Chead k=H k) ?_ ?_ k
    · intro j
      have e : Fin.castLE le (Fin.castAdd 2 j)=Fin.castAdd (B.b+f) (Fin.cast hq.symm j) := Fin.ext rfl
      change (P' (Fin.castAdd 2 j)).prepare.head=V (Fin.castLE le (Fin.castAdd 2 j))
      rw [eqhead,e]
      simp only [V,Fin.addCases_left]
    · intro j
      have e : Fin.castLE le (Fin.natAdd 3 j)=Fin.natAdd B.q (Fin.castAdd f (Fin.cast hb.symm j)) := by
        apply Fin.ext
        change 3+j.val=B.q+j.val
        omega
      change (P' (Fin.natAdd 3 j)).prepare.head=V (Fin.castLE le (Fin.natAdd 3 j))
      rw [eqhead,e]
      simp only [V,Fin.addCases_right,Fin.addCases_left]
  have headAt k : (P' k).prepare.head=H k := congrFun headEq k
  let picks (i : Fin 3) := B.pick (Fin.cast ha.symm i)
  have matchSites i := get (picks i).1 (picks i).2
  let j (i : Fin 3) := Classical.choose (matchSites i)
  let u (i : Fin 3) := Classical.choose (Classical.choose_spec (matchSites i))
  let pick (i : Fin 3) : Sigma (fun k=>Fin (threePairsTwoGuardRank k+1)) := ⟨j i,u i⟩
  have pickEq i : C (pick i).1 (pick i).2=B.A (picks i).1 (picks i).2 :=
    Classical.choose_spec (Classical.choose_spec (matchSites i))
  obtain ⟨ei,ew,ey'⟩ := B.three_tail_full_circuit_probe ha hs P y yl wi ey
  let q := fun i : Fin 4=>w i.succ/w 0
  have qp i : 0<q i := (dual_positive_quantities_nonzero _ _ (wp i.succ) (wp 0)).2.2.2
  have bal : coordinates E q=(fun j=> -(H 0 j)) := by
    funext j
    have eq : q=(fun i=>(1/w 0)*w i.succ) := funext (fun i=>by dsimp [q];grind only)
    rw [eq,AwgnFieldProjection.coordinates_scale]
    have z := congrFun wz j
    change finSum (fun i=>w i*H i j)=0 at z
    rw [AwgnFieldProjection.finSum_succ] at z
    change w 0*H 0 j+coordinates E (fun i=>w i.succ) j=0 at z
    have n : w 0≠0 := by have p:=wp 0;grind only
    have aux := div_mul_cancel (a:=(1:R)) n
    have t := congrArg (fun u:R=>u*(1/w 0)) z
    grind only
  exact physical_three_pairs_two_guards_terminal P.frame ω v C cg ci cd P' B.F y B.fm fa yl P.WL sp P.iw P.iv
    pick q qp
    (by simpa only [headAt,pickEq,picks,E] using ei)
    (fun i j=>by simpa only [headAt,pickEq,picks,E] using ew i j)
    (fun i j=>by simpa only [headAt,pickEq,picks,E] using ey' i j)
    (by simpa only [headAt,E] using bal)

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
