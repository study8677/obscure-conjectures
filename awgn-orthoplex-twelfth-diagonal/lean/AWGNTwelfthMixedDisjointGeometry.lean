import AWGNTwelfthMixedDisjointAligned
import AWGNTwelfthAlignedDisjointNormalLine
import AWGNOpposedHistoricalSponsorsNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

private theorem independent_guard_norm_positive {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (j : Fin B.b) : 0<dot (v (B.D j)) (v (B.D j)) := by
  classical
  have h := AwgnFieldProjection.dot_self_nonneg (v (B.D j))
  apply Classical.byContradiction
  intro no
  have z := AwgnFieldProjection.dot_self_eq_zero (v (B.D j)) (by grind only)
  let c : Fin B.b→R := fun i=>if i=j then 1 else 0
  have C u : AwgnFieldProjection.coordinates (fun i=>v (B.D i)) c u=0 := by
    change AwgnFieldProjection.finSum (fun i=>c i*v (B.D i) u)=0
    have e : (fun i=>c i*v (B.D i) u)=(fun _=>0) := by
      funext i
      by_cases hi : i=j
      · subst i;rw [z u,AwgnFieldToolkit.mul_zero]
      · simp only [c,hi,ite_false,AwgnFieldToolkit.zero_mul]
    rw [e,AwgnFieldProjection.finSum_zero]
  have H := B.dd c C j
  simp only [c,ite_true] at H
  grind only

set_option maxHeartbeats 23000000 in
theorem TenthLowFamilyLabelsSixResidual.mixed_disjoint_guard_normal_geometry {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ik : i≠k) (jk : j≠k) (rk : (B.k i+B.k j)+B.k k=3) (d e : Fin B.b)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r q : R) (rp : 0<r) (qp : 0<q)
    (op : ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0)
    (oq : ∀ a,(P.cov j).pk.val a+q*v (B.D e) a=0)
    (sp : ∀ t,0<s t)
    (A : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (B.activatesOneSites i d) (B.activatesOneProbes i d))
    (C : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (B.activatesOneSites j e) (B.activatesOneProbes j e))
    (time : ∀ t,C.σ t=A.σ t)
    (sep : ∀ a b,B.activatesOneSites i d a≠B.activatesOneSites j e b)
    (ort : ∀ a b,dot (B.activatesOneProbes i d a) (B.activatesOneProbes j e b)=0)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn A P.W0 ω v σ)
    (PC : HistoricalCompactOn (C.withExactScheduleSix A.σ time) P.W0 ω v σ) :
    let E := B.activatesOneProbes i d
    let V := B.activatesOneProbes j e
    let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let Q := joinVectors (joinVectors E V) T
    ∃ (sz : ((B.k i+1)+(B.k j+1))+B.k k=5),
      let E5 := fun a : Fin 5=>Q (Fin.cast sz.symm a)
      CoordinateIndependent E5 ∧ (∀ a b,dot (P.W0 a) (E5 b)=0) ∧
      (∀ a,dot (E5 a) PA.val=0) ∧ (∀ a,dot (E5 a) PC.val=0) ∧
      (∀ a,dot (E5 a) (P.cov k).pk.val=0) ∧ (∀ a b,dot (E5 a) (y b)=0) := by
  intro E V T Q
  let good := fun D=>D∈base
  let τ := fun t=>A.σ (σ t)
  have ts := strict_steps_compose_sequences A.σ σ A.ss ss
  let p := fun u=>(P.cov u).pk
  have oi : (p i).val=(fun a=> -(r*v (B.D d) a)) := funext (fun a=>by have h:=op a;dsimp [p];grind only)
  have oj : (p j).val=(fun a=> -(q*v (B.D e) a)) := funext (fun a=>by have h:=oq a;dsimp [p];grind only)
  let Si := HistoricalGuardSponsor.ofCover (p i) (B.am i) sp _ r rp iz oi
  let Sj := HistoricalGuardSponsor.ofCover (p j) (B.am j) sp _ q qp jz oj
  let left := B.activatesOneSites i d
  let right := B.activatesOneSites j e
  have ia a b : B.A i a≠right b := by
    have H := sep (Fin.castAdd 1 a) b
    simpa only [right,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using H
  have je a b : B.A j a≠left b := by
    have H := Ne.symm (sep b (Fin.castAdd 1 a))
    simpa only [left,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using H
  have ds b : B.D d≠right b := by
    have H := sep (Fin.natAdd (B.k i+1) (0:Fin 1)) b
    simpa only [right,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using H
  have es b : B.D e≠left b := by
    have H := Ne.symm (sep b (Fin.natAdd (B.k j+1) (0:Fin 1)))
    simpa only [left,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using H
  have ka a b : B.A k a≠left b := Fin.addCases (motive:=fun b=>B.A k a≠left b)
    (fun u=>by simpa only [left,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.dis k i (Ne.symm ik) a u)
    (fun _=>by simpa only [left,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d k a)) b
  have kc a b : B.A k a≠right b := Fin.addCases (motive:=fun b=>B.A k a≠right b)
    (fun u=>by simpa only [right,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.dis k j (Ne.symm jk) a u)
    (fun _=>by simpa only [right,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da e k a)) b
  have da : dot (v (B.D e)) PA.val=0 :=
    PA.noReturnFromSponsor sp _ (Sj.along τ ts) je (PA.polar _ (B.dm e) es (B.dz e))
  have dc : dot (v (B.D d)) PC.val=0 :=
    PC.noReturnFromSponsor sp _ (Si.along τ ts) ia (PC.polar _ (B.dm d) ds (B.dz d))
  have aj : ∀ a,dot (v (B.A j a)) PA.val=0 :=
    PA.orthogonalPositiveCore _ (B.am j) (B.az j) je (B.l j) (B.lp j) (B.lz j)
  have ci : ∀ a,dot (v (B.A i a)) PC.val=0 :=
    PC.orthogonalPositiveCore _ (B.am i) (B.az i) ia (B.l i) (B.lp i) (B.lz i)
  have at' : ∀ a,dot (v (B.A k a)) PA.val=0 :=
    PA.orthogonalPositiveCore _ (B.am k) (B.az k) ka (B.l k) (B.lp k) (B.lz k)
  have ct : ∀ a,dot (v (B.A k a)) PC.val=0 :=
    PC.orthogonalPositiveCore _ (B.am k) (B.az k) kc (B.l k) (B.lp k) (B.lz k)
  let g := fun t u=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D u)) 0
  have gl u : RealConverges (fun t=>g t u) 0 := B.dz u ▸ P.iw _ (B.dm u)
  have vpy u a : dot (v (B.D u)) (y a)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (B.D u)) (fun t=>Z t (B.F a))
      (fun t=>g t u) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _)) (gl u)
      (P.iv _ (B.dm u)) (yl a)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm u) (B.fm a) (B.df u a))
  have yD a : dot (v (B.D d)) (y a)=0 :=
    finite_exterior_no_return_from_historical_sponsor Si (B.F a) (B.fm a) (B.fa a i) (y a) (yl a) (vpy d a)
  have yF a : dot (v (B.D e)) (y a)=0 :=
    finite_exterior_no_return_from_historical_sponsor Sj (B.F a) (B.fm a) (B.fa a j) (y a) (yl a) (vpy e a)
  let U := fun t=>coordinates (fun a=>Z t (B.A k a)) ((p k).α t)
  let Rf := fun t=>orthogonalResidual (fun a=>P.W t ((p k).p a)) ((p k).h t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t) 0
  have pkD u : dot (v (B.D u)) (p k).val≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive _ Rf (fun t=>Z t (B.D u)) w (fun t=>g t u)
      K (p k).weight 0 (p k).val (v (B.D u)) (covering_simplex_external_relative (p k) _ (B.dm u) (B.da u k))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (p k).weightL (gl u) (by rw [AwgnFieldToolkit.mul_zero]) (p k).valL (P.iv _ (B.dm u))
  have pd : dot (v (B.D d)) (p k).val=0 :=
    simplex_covering_no_return_from_historical_sponsor (p k) _ sp Si (B.dis i k ik) (pkD d)
  have pe : dot (v (B.D e)) (p k).val=0 :=
    simplex_covering_no_return_from_historical_sponsor (p k) _ sp Sj (B.dis j k jk) (pkD e)
  let gg := fun u=>simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k u)=>⟨u,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have ty u a (b : Fin (B.k u)) : dot (v (B.A u b.succ)) (y a)=0 := by
    simpa only [Fin.addCases_right] using (gg u).2.1 b (Fin.natAdd B.q a)
  have tk u (a : Fin (B.k u)) : dot (v (B.A u a.succ)) (p k).val=0 := by
    simpa only [Fin.addCases_left] using (gg u).2.1 a (Fin.castAdd f k)
  have ga := independent_guard_norm_positive B d
  have gb := independent_guard_norm_positive B e
  have ei : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent i) (one_row_independent_of_positive _ ga) (fun a _=>B.ed i a.succ d)
  have vi : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent j) (one_row_independent_of_positive _ gb) (fun a _=>B.ed j a.succ e)
  let D := joinVectors E V
  have DI : CoordinateIndependent D := AwgnFieldProjection.independent_orthogonal_join _ _ ei vi ort
  have et a b : dot (E a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (E a) (T b)=0)
    (fun a=>by simpa only [E,T,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i k ik a.succ b.succ)
    (fun _=>by simpa only [E,T,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed k b.succ d) a
  have vt a b : dot (V a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (V a) (T b)=0)
    (fun a=>by simpa only [V,T,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao j k jk a.succ b.succ)
    (fun _=>by simpa only [V,T,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed k b.succ e) a
  have dt a b : dot (D a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (D a) (T b)=0)
    (fun a=>by simpa only [D,joinVectors,Fin.addCases_left] using et a b)
    (fun a=>by simpa only [D,joinVectors,Fin.addCases_right] using vt a b) a
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ DI (B.tail_independent k) dt
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have wn U (Ug : good U) a : dot (P.W0 a) (v U)=0 := geo.2.1 U Ug _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ Ug) a
  have ref (x : Fin (n+6)→R) (ef : ∀ a,dot (E a) x=0)
      (vf : ∀ a,dot (V a) x=0) (tf : ∀ a,dot (T a) x=0) l : dot (Q l) x=0 :=
    Fin.addCases (motive:=fun l=>dot (Q l) x=0)
      (fun l=>Fin.addCases (motive:=fun l=>dot (Q (Fin.castAdd (B.k k) l)) x=0)
        (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ef a)
        (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left,Fin.addCases_right] using vf a) l)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tf a) l
  have probe (u : Fin B.q) (g : Fin B.b) (x : Fin (n+6)→R)
      (tail : ∀ a : Fin (B.k u),dot (v (B.A u a.succ)) x=0) (guard : dot (v (B.D g)) x=0) a :
      dot (B.activatesOneProbes u g a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (B.activatesOneProbes u g a) x=0)
      (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using tail a)
      (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using guard) a
  have qw a b : dot (P.W0 a) (Q b)=0 := by
    rw [dot_comm]
    exact ref _ (probe i d _ (fun t=>(dot_comm _ _).trans (wn _ (B.am i t.succ) a)) ((dot_comm _ _).trans (wn _ (B.dm d) a)))
      (probe j e _ (fun t=>(dot_comm _ _).trans (wn _ (B.am j t.succ) a)) ((dot_comm _ _).trans (wn _ (B.dm e) a)))
      (fun t=>(dot_comm _ _).trans (wn _ (B.am k t.succ) a)) b
  have sz : ((B.k i+1)+(B.k j+1))+B.k k=5 := by omega
  refine ⟨sz,independent_rows_cast sz.symm _ qi,(fun a b=>qw a _),?_,?_,?_,?_⟩
  · intro a
    exact ref _ PA.orthE (probe j e _ (fun t=>aj t.succ) da) (fun t=>at' t.succ) _
  · intro a
    exact ref _ (probe i d _ (fun t=>ci t.succ) dc) PC.orthE (fun t=>ct t.succ) _
  · intro a
    exact ref _ (probe i d _ (tk i) pd) (probe j e _ (tk j) pe) (tk k) _
  · intro a b
    exact ref _ (probe i d _ (ty i b) (yD b)) (probe j e _ (ty j b) (yF b)) (ty k b) _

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
