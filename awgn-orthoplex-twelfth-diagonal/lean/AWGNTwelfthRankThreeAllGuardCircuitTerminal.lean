import AWGNTwelfthRankThreeInitialAllGuardsTerminal
import AWGNFinitePositiveCircuitReindex
import AWGNFourCoefficientSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates joinVectors CoordinateIndependent finSum)

private theorem fin_two_cases : ∀ j : Fin 2,j=0 ∨ j=1 := by decide

private theorem fin_three_cases : ∀ j : Fin 3,j=0 ∨ j=1 ∨ j=2 := by decide

set_option maxHeartbeats 18000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_all_guard_circuit_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=2)
    (rk : ∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=3)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    {z : Nat} (E : Fin z→Fin B.q) (Ez : ∀ j,(P.cov (E j)).pk.weight=0)
    (I : Fin 3→Fin (B.b+z)) (Ii : Function.Injective I)
    (hit : ∀ j : Fin B.b,∃ a,I a=Fin.castAdd z j)
    (c : Fin 3→R) (cp : ∀ j,0<c j)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
    coordinates (fun i=>D (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>D (I (omitFamilyIndex i j)))) →
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  classical
  intro D cz baseI
  let U := fun j : Fin 2=>Fin.cast hb.symm j
  let P0 := fun j : Fin B.b=>Classical.choose (hit j)
  have HP j : I (P0 j)=Fin.castAdd z j := Classical.choose_spec (hit j)
  have PI : Function.Injective P0 := by
    intro a b e
    exact Fin.ext (congrArg (fun j : Fin (B.b+z)=>j.val) ((HP a).symm.trans ((congrArg I e).trans (HP b))))
  let A := P0 (U 0)
  let C := P0 (U 1)
  have ac : A≠C := fun e=>(by decide : (0:Fin 2)≠1) (Fin.ext (congrArg (fun j : Fin B.b=>j.val) (PI e)))
  let q := 3-A.val-C.val
  have qlt : q<3 := by
    have a:=A.isLt;have b:=C.isLt;have e : A.val≠C.val := fun h=>ac (Fin.ext h)
    dsimp [q];omega
  let H : Fin 3 := ⟨q,qlt⟩
  have ha : H≠A := by
    intro e
    have t : q=A.val := congrArg Fin.val e
    have a:=A.isLt;have b:=C.isLt;have e' : A.val≠C.val := fun h=>ac (Fin.ext h)
    dsimp [q] at t;omega
  have hc : H≠C := by
    intro e
    have t : q=C.val := congrArg Fin.val e
    have a:=A.isLt;have b:=C.isLt;have e' : A.val≠C.val := fun h=>ac (Fin.ext h)
    dsimp [q] at t;omega
  have im : ∃ x,I H=Fin.natAdd B.b x := by
    have P1 (i : Fin (B.b+z)) : I H=i→∃ x,I H=Fin.natAdd B.b x := by
      refine Fin.addCases (motive:=fun i=>I H=i→∃ x,I H=Fin.natAdd B.b x) ?_ ?_ i
      · intro j ej
        have neq : H=P0 j := Ii (ej.trans (HP j).symm)
        rcases fin_two_cases (Fin.cast hb j) with e|e
        · exact (ha (neq.trans (congrArg P0 (Fin.ext (congrArg (fun j : Fin 2=>j.val) e))))).elim
        · exact (hc (neq.trans (congrArg P0 (Fin.ext (congrArg (fun j : Fin 2=>j.val) e))))).elim
      · intro x e;exact ⟨x,e⟩
    exact P1 (I H) rfl
  obtain ⟨x,ex⟩ := im
  let L : Fin 3→Fin 3 := Fin.cases H (Fin.cases A (fun _ : Fin 1=>C))
  have LI : Function.Injective L := by
    intro a b e
    rcases fin_three_cases a with rfl|rfl|rfl <;> rcases fin_three_cases b with rfl|rfl|rfl
    all_goals first | rfl | exact (ha e).elim | exact (ha e.symm).elim |
      exact (hc e).elim | exact (hc e.symm).elim | exact (ac e).elim | exact (ac e.symm).elim
  obtain ⟨coef,pp,zr,_⟩ := positive_circuit_reindex (fun i=>D (I i)) c cp cz baseI L LI
  let i := E x
  let V : Fin 3→Fin (n+6)→R := Fin.cases (P.cov i).pk.val
    (fun j : Fin 2=>v (B.D (U j)))
  have ev : (fun j=>D (I (L j)))=V := by
    funext j
    refine Fin.cases (motive:=fun j=>D (I (L j))=V j) ?_ ?_ j
    · change D (I H)=(P.cov i).pk.val
      rw [ex]
      simp only [D,joinVectors,Fin.addCases_right,i]
    · intro j
      rcases fin_two_cases j with rfl|rfl
      · change D (I (P0 (U 0)))=v (B.D (U 0))
        rw [HP]
        simp only [D,joinVectors,Fin.addCases_left]
      · change D (I (P0 (U 1)))=v (B.D (U 1))
        rw [HP]
        simp only [D,joinVectors,Fin.addCases_left]
  rw [ev] at zr
  let lam := fun j : Fin B.b=>coef (Fin.cast hb j).succ/coef 0
  have ppL j : 0<lam j := (dual_positive_quantities_nonzero _ _ (pp _) (pp 0)).2.2.2
  have old : (P.cov i).pk.val=(fun u=> -(coordinates (fun j=>v (B.D j)) lam u)) := by
    funext u
    have J := congrFun zr u
    change finSum (fun j : Fin 3=>coef j*V j u)=0 at J
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at J
    change coef 0*(P.cov i).pk.val u+(coef 1*v (B.D (U 0)) u+coef 2*v (B.D (U 1)) u)=0 at J
    have J' := awgn_normalize_quad (coef 0) (coef 1) (coef 2) 0 ((P.cov i).pk.val u)
      (v (B.D (U 0)) u) (v (B.D (U 1)) u) 0 (pp 0) (by grind only)
    have Eq : coordinates (fun j=>v (B.D j)) lam u =
        (coef 1/coef 0)*v (B.D (U 0)) u+(coef 2/coef 0)*v (B.D (U 1)) u := by
      change finSum (fun j=>lam j*v (B.D j) u)=_
      rw [←cast_fin_sum hb.symm]
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    rw [Eq]
    grind only
  exact B.rank_three_initial_all_guards_terminal hq hb rk P i (Ez x) lam ppL old K0 sp y yl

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
