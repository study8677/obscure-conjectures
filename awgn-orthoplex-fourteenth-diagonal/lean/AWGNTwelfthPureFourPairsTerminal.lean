import AWGNTwelfthRankFourOpposedFamilyRoutes
import AWGNTwelfthRankFourRetainedOpposedTerminal
import AWGNTwelfthRankFourMixedOpposedTerminal
import AWGNTwelfthRankFourTripleWithRetainedTerminal
import AWGNTwelfthPureRankFourSupportRoutes
import AWGNOmitTwoFamilyIndices

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

private theorem pure_four_fin_three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  by_cases p : i.val=0
  · exact Or.inl (Fin.ext p)
  · by_cases q : i.val=1
    · exact Or.inr (Or.inl (Fin.ext q))
    · exact Or.inr (Or.inr (Fin.ext (by have h:=i.isLt;change i.val=2;omega)))

set_option maxHeartbeats 16000000 in
theorem TenthLowFamilyLabelsSixResidual.pure_four_pairs_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=4) (hq : B.q=4) (hb : B.b=0)
    (pp : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l) (dep : B.dependent P)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  rcases B.pure_rank_four_support_routes ha hb P dep y yl with ⟨i,j,ij,iz,jz,⟨a,b,ap,bp,rel⟩⟩ |
    ⟨i,j,k,ij,ik,jk,iz,jz,kz,⟨a,b,c,ap,bp,cp,rel⟩⟩
  · let r₀ := b/a
    have r₀p : 0<r₀ := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
    have cancel u : (P.cov i).pk.val u+r₀*(P.cov j).pk.val u=0 := by
      have J := awgn_normalize_quad a b 0 0 ((P.cov i).pk.val u) ((P.cov j).pk.val u) 0 0 ap
        (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rel u)
      simpa only [r₀,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using J
    have old : (P.cov i).pk.val=(fun u=> -(r₀*(P.cov j).pk.val u)) := by
      funext u;have J:=cancel u;grind only
    obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ij P iz jz r₀ r₀p cancel K0 sp y yl
    let i₀ := Fin.cast hq i
    let j₀ := Fin.cast hq j
    have i₀j₀ : i₀≠j₀ := fun e=>ij (Fin.ext (congrArg (fun u : Fin 4=>u.val) e))
    let k₀ := omitTwoFamilyIndices (q:=2) i₀ j₀ i₀j₀
    let I := fun u=>Fin.cast hq.symm (k₀ u)
    have ii : Function.Injective I := fun u v e=>omitTwoFamilyIndices_inj i₀ j₀ i₀j₀
      (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
    have ni u : I u≠i := fun e=>omitTwoFamilyIndices_left i₀ j₀ i₀j₀ u (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
    have nj u : I u≠j := fun e=>omitTwoFamilyIndices_right i₀ j₀ i₀j₀ u (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
    obtain ⟨R0⟩ := H.rank_four_family_first_packet I ni nj sp
    rcases R0.second_line_routes ij ii ni nj (by simp only [pp]) sp yl with out|⟨relS,u,w,uw,uz,wz,⟨r,rp,re⟩,others⟩
    · exact Or.inr (Or.inl out)
    · let z := fun a : Fin 2=>(Fin.castAdd f a).succ
      let fin := fun a : Fin f=>(Fin.natAdd 2 a).succ
      let pc := fun u=>(P.cov (I u)).pk
      let G : Fin ((2+f)+1)→R := Fin.cases R0.Ω (Fin.addCases (fun k=>(pc k).weight) (fun _ : Fin f=>1))
      have uz' : G u=0 := uz
      have wz' : G w=0 := wz
      have typ k (hz : G k=0) : k=0 ∨ ∃ a,k=z a := by
        revert hz
        refine Fin.cases (motive:=fun k=>G k=0→k=0 ∨ ∃ a,k=z a) (fun _=>Or.inl rfl) ?_ k
        intro l
        refine Fin.addCases (motive:=fun l=>G l.succ=0→l.succ=0 ∨ ∃ a,l.succ=z a) (fun a _=>Or.inr ⟨a,rfl⟩) ?_ l
        intro a h
        simp only [G,Fin.cases_succ,Fin.addCases_right] at h
        grind only
      have zn k : z k≠0 := Fin.succ_ne_zero _
      have zi : Function.Injective z := fun a b e=>Fin.ext (by
        have e0:=congrArg (fun u : Fin ((2+f)+1)=>u.val) e
        change a.val+1=b.val+1 at e0
        omega)
      have fn k : fin k≠0 := Fin.succ_ne_zero _
      have fz k l : fin k≠z l := by
        intro e
        have e0:=congrArg (fun u : Fin ((2+f)+1)=>u.val) e
        change 2+k.val+1=l.val+1 at e0
        have h:=l.isLt
        omega
      let τ := fun t=>R0.σ t+H.J
      have ts : AwgnBisection.StrictSteps τ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
      have fourth a : ∃ b : Fin 2,b≠a := by
        by_cases h : a=0
        · exact ⟨1,by rw [h];decide⟩
        · exact ⟨0,Ne.symm h⟩
      have qzero k (wp : 0<(pc k).weight) (eq : (pc k).val=(fun _=>0)) a :
          RealConverges (fun t=>orthogonalResidual (fun l=>P.W (τ t) ((pc k).p l))
          ((pc k).h (τ t)) (coordinates (fun l=>Z (τ t) (B.A (I k) l)) ((pc k).α (τ t))) a) 0 := by
        have T := recovery_limit_when_weight_positive _ _ _ _ wp (pc k).weightL ((pc k).valL a)
        have e : (pc k).val a/(pc k).weight=0 := by rw [congrFun eq a];grind only
        rw [e] at T
        exact limit_along_strict_steps _ _ T τ ts
      apply Or.inr; apply Or.inr
      rcases typ u uz' with u0|⟨aR,ua⟩ <;> rcases typ w wz' with w0|⟨bR,wd⟩
      · exact (uw (u0.trans w0.symm)).elim
      · subst u; subst w
        obtain ⟨k,ka⟩ := fourth bR
        have oth := others (z k) (by exact zn k) (fun e=>ka (zi e))
        have wy : ∀ l j,RealConverges (fun t=>Z (τ t) (B.F l) j) 0 := by
          intro l j
          have e : y l=(fun _=>0) := by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using (others (fin l) (fn l) (fz l bR)).2
          rw [←congrFun e j]
          exact limit_along_strict_steps _ _ (yl l j) τ ts
        have rr : R0.x=(fun u=> -(r*(pc bR).val u)) := by
          funext u
          have E : R0.x u+r*(pc bR).val u=0 := by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using re u
          grind only
        exact R0.mixed_opposed_terminal ii ni nj bR k (Ne.symm ka) (by simp only [pp]) K0 sp yl uz (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using wz) r rp rr
          (by simpa only [z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left] using relS _ _ uw) (qzero k (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using oth.1) (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using oth.2)) wy
      · subst u; subst w
        obtain ⟨k,ka⟩ := fourth aR
        have oth := others (z k) (fun e=>ka (zi e)) (zn k)
        have wy : ∀ l j,RealConverges (fun t=>Z (τ t) (B.F l) j) 0 := by
          intro l j
          have e : y l=(fun _=>0) := by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using (others (fin l) (fz l aR) (fn l)).2
          rw [←congrFun e j]
          exact limit_along_strict_steps _ _ (yl l j) τ ts
        have rr : R0.x=(fun u=> -((1/r)*(pc aR).val u)) := by
          funext u
          have E : (pc aR).val u+r*R0.x u=0 := by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using re u
          have J := awgn_normalize_quad r 1 0 0 (R0.x u) ((pc aR).val u) 0 0 rp
            (by rw [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero,AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul];grind only)
          grind only
        exact R0.mixed_opposed_terminal ii ni nj aR k (Ne.symm ka) (by simp only [pp]) K0 sp yl wz (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using uz) (1/r)
          (inverse_positive_of_positive _ rp) rr
          (by
            have rs0 := relS _ _ uw
            simp only [z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left] at rs0
            exact relative_score_tail_swap_dot _ _ _ _ K rs0) (qzero k (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using oth.1) (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using oth.2)) wy
      · subst u; subst w
        have e : aR≠bR := fun h=>uw (congrArg z h)
        have oth := others 0 (Ne.symm (zn aR)) (Ne.symm (zn bR))
        have wy : ∀ l j,RealConverges (fun t=>Z (τ t) (B.F l) j) 0 := by
          intro l j
          have e : y l=(fun _=>0) := by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using (others (fin l) (fz l aR) (fz l bR)).2
          rw [←congrFun e j]
          exact limit_along_strict_steps _ _ (yl l j) τ ts
        have zero a : RealConverges (fun t=>orthogonalResidual (fun l=>P.W (τ t) (R0.head.p l))
          (R0.head.hp t) (coordinates (fun l=>Z (τ t) (B.opposedSites i j l)) (H.α (R0.σ t))) a) 0 := by
          have x0 : R0.x=(fun _=>0) := by simpa only [Fin.cases_zero] using oth.2
          have w0 : 0<R0.Ω := by simpa only [Fin.cases_zero] using oth.1
          have T := recovery_limit_when_weight_positive _ _ _ _ w0 R0.wL (R0.xL a)
          have e : R0.x a/R0.Ω=0 := by rw [congrFun x0 a];grind only
          exact e ▸ T
        exact R0.retained_opposed_terminal ii ni nj aR bR e (by simp only [pp]) K0 sp yl iz jz r₀ r₀p old (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using uz) (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using wz) r rp (fun j=>by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using re j) zero wy
  · let I : Fin 3→Fin B.q := Fin.cases i (Fin.cases j (fun _=>k))
    let w : Fin 3→R := Fin.cases a (Fin.cases b (fun _=>c))
    have Ii : Function.Injective I := by
      intro x y e
      rcases pure_four_fin_three_cases x with rfl|rfl|rfl <;> rcases pure_four_fin_three_cases y with rfl|rfl|rfl
      all_goals first | rfl | exact (ij e).elim | exact (ik e).elim | exact (jk e).elim |
        exact (ij e.symm).elim | exact (ik e.symm).elim | exact (jk e.symm).elim
    have Iz x : (P.cov (I x)).pk.weight=0 := Fin.cases (motive:=fun x=>(P.cov (I x)).pk.weight=0) iz
      (Fin.cases (motive:=fun x=>(P.cov (I x.succ)).pk.weight=0) jz (fun _=>kz)) x
    have wp x : 0<w x := Fin.cases (motive:=fun x=>0<w x) ap (Fin.cases (motive:=fun x=>0<w x.succ) bp (fun _=>cp)) x
    have wz : coordinates (fun x=>(P.cov (I x)).pk.val) w=(fun _=>0) := by
      funext u
      rw [awgn_coordinates_three]
      exact rel u
    let l₀ := 6-i.val-j.val-k.val
    have iv:=i.isLt;have jv:=j.isLt;have kv:=k.isLt
    have vi : i.val≠j.val := fun e=>ij (Fin.ext e)
    have vk : i.val≠k.val := fun e=>ik (Fin.ext e)
    have vj : j.val≠k.val := fun e=>jk (Fin.ext e)
    let l : Fin B.q := ⟨l₀,by dsimp [l₀];omega⟩
    have li (x : Fin 3) : l≠I x := by
      intro e
      have t := congrArg (fun a : Fin B.q=>a.val) e
      rcases pure_four_fin_three_cases x with rfl|rfl|rfl
      · change l₀=i.val at t;dsimp [l₀] at t;omega
      · change l₀=j.val at t;dsimp [l₀] at t;omega
      · change l₀=k.val at t;dsimp [l₀] at t;omega
    exact Or.inl (B.rank_four_triple_with_retained_terminal P I Ii Iz w wp wz l li (by simp only [pp]) K0 sp y yl)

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
