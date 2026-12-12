import AWGNTwelfthTwiceActivatedHeadOpposedTerminal
import AWGNTwelfthRankThreeTwoGuardsAfterOpposed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FirstMixedGuardFamilyPacket.twice_activated_head_closes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I)
    (ii : Function.Injective I) (ni : ∀ u,I u≠i)
    (rank : B.k i+(B.k (I 0)+B.k (I 1))=3)
    (e : Fin B.b) (ed : e≠d) (de : dot (v (B.D d)) (v (B.D e))=0)
    (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (iz : (P.cov i).pk.weight=0) (r₀ : R) (rp₀ : 0<r₀)
    (op₀ : ∀ a,(P.cov i).pk.val a+r₀*v (B.D d) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (z : R0.Ω=0) (opp : PositivePairCancellation R0.x (v (B.D e))) :
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) ∨ B.opposed_two_macros P := by
  rcases R0.twice_activated_head_dispatch ii ni rank e ed de ep iz r₀ rp₀ op₀ K0 sp yl z opp with
    done|⟨act,σ,ss,head,Ei,Ew,guardOr,pending⟩
  · exact Or.inl done
  obtain ⟨relS,u,w,uw,uz,wz,⟨r,rp,re⟩,others⟩ := pending
  let z := fun a : Fin 2=>(Fin.castAdd f a).succ
  let fin := fun a : Fin f=>(Fin.natAdd 2 a).succ
  let pc := fun u=>(P.cov (I u)).pk
  let G : Fin ((2+f)+1)→R := Fin.cases head.weight (Fin.addCases (fun k=>(pc k).weight) (fun _ : Fin f=>1))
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
  let τ := fun t=>act.σ (σ t)
  have ts : AwgnBisection.StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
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
  have allRank (a b : Fin 2) (n : a≠b) : B.k i+(B.k (I a)+B.k (I b))=3 := by
    have each : ∀ a : Fin 2,a=0 ∨ a=1 := by decide
    rcases each a with rfl|rfl <;> rcases each b with rfl|rfl
    · exact (n rfl).elim
    · exact rank
    · simpa only [Nat.add_comm (B.k (I 0)) (B.k (I 1))] using rank
    · exact (n rfl).elim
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
    have rr : head.val=(fun u=> -(r*(pc bR).val u)) := by
      funext u
      have E : head.val u+r*(pc bR).val u=0 := by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using re u
      grind only
    refine Or.inr (Or.inl ?_)
    exact head.twice_activated_head_opposed_terminal e ed ss ii ni Ei Ew bR k (Ne.symm ka) (allRank bR k (Ne.symm ka)) (guardOr bR) K0 sp yl uz (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using wz) r rp rr
      (by simpa only [z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left] using relS _ _ uw) (qzero k (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using oth.1) (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using oth.2)) wy
  · subst u; subst w
    obtain ⟨k,ka⟩ := fourth aR
    have oth := others (z k) (fun e=>ka (zi e)) (zn k)
    have wy : ∀ l j,RealConverges (fun t=>Z (τ t) (B.F l) j) 0 := by
      intro l j
      have e : y l=(fun _=>0) := by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using (others (fin l) (fz l aR) (fn l)).2
      rw [←congrFun e j]
      exact limit_along_strict_steps _ _ (yl l j) τ ts
    have rr : head.val=(fun u=> -((1/r)*(pc aR).val u)) := by
      funext u
      have E : (pc aR).val u+r*head.val u=0 := by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using re u
      have J := awgn_normalize_quad r 1 0 0 (head.val u) ((pc aR).val u) 0 0 rp
        (by rw [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero,AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul];grind only)
      grind only
    refine Or.inr (Or.inl ?_)
    exact head.twice_activated_head_opposed_terminal e ed ss ii ni Ei Ew aR k (Ne.symm ka) (allRank aR k (Ne.symm ka)) (guardOr aR) K0 sp yl wz (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using uz) (1/r)
      (inverse_positive_of_positive _ rp) rr
      (by
        have rs0 := relS _ _ uw
        simp only [z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left] at rs0
        exact relative_score_tail_swap_dot _ _ _ _ K rs0) (qzero k (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using oth.1) (by simpa only [fin,z,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right] using oth.2)) wy
  · subst u; subst w
    have ab : aR≠bR := fun e=>uw (congrArg z e)
    have iq : I aR≠I bR := fun e=>ab (ii e)
    have az : (pc aR).weight=0 := by simpa only [G,z,Fin.cases_succ,Fin.addCases_left] using uz
    have bz : (pc bR).weight=0 := by simpa only [G,z,Fin.cases_succ,Fin.addCases_left] using wz
    have eq a : (pc aR).val a+r*(pc bR).val a=0 := by
      simpa only [z,Fin.cases_succ,Fin.addCases_left] using re a
    exact Or.inr (Or.inr ⟨I aR,I bR,r,iq,az,bz,rp,eq⟩)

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
