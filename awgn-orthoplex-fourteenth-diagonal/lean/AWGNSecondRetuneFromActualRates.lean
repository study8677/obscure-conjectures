import AWGNRetunedMergeInheritsActualRates
import AWGNMultistageRegularFullActivation
import AWGNWeightedRatesFromEitherNestedGauge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg le_of_lt div_mul_cancel)

set_option maxHeartbeats 18000000 in
theorem multistage_regular_exact_retune_from_actual_rates {m n a h d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (E : Fin h→Fin d→R) (V : Fin 1→Fin d→R)
    (EI : CoordinateIndependent (joinVectors E V)) (EW : ∀ i j,dot (W0 i) (joinVectors E V j)=0)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin 1→CentroidBlock m)
    (sg : ∀ i,good (Fin.addCases A B i))
    (dist : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (s q g : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (_sp : ∀ t,0<s t) (gp : ∀ t,0<g t) (qp : ∀ t,0<q t)
    (gap : RealConverges (fun t=>g t/q t) 0)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (room : ∀ j i,∃ B:R,0≤B ∧ ∃ T,∀ t,T≤t→realAbs (D t j i/(g t*α t i))≤B)
    (x : Fin d→R) (c L : Fin 1→R) (cp : ∀ i,0<c i)
    (anti : x=(fun j=> -(coordinates V c j))) :
    let AA := fun t i=>Z t (A i)
    let BB := fun t i=>Z t (B i)
    let hw := fr.2.2.2.2.2.2.2.1
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>BB t i) 0
    let _NA := fun t i=>centroidRawProfile (AA t i)
    let _NB := fun t i=>centroidRawProfile (BB t i)
    (∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W t) (hw t) (AA t l)) (D t i) j) (E i j)) →
    (∀ i j,RealConverges (fun t=>z t i*BB t i j) (V i j)) →
    (∀ i,RealConverges (fun t=>z t i) 0) →
    (∀ j,RealConverges (fun t=>q t*orthogonalResidual (W t) (hw t) (coordinates (AA t) (α t)) j) (x j)) →
    (∀ j,RealConverges (fun t=>q t*z t j*(K-dot (coordinates (AA t) (α t)) (BB t j))) (L j)) →
    (∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (AA t) K i j*α t j/α t i) 0) →
    ∃ J : Nat,∃ θ : Nat→Fin (a+1)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (fun l=>Z (t+J) (Fin.addCases A B l)) K i j*θ t j/θ t i) 0) ∧
      ∀ t i,dot (joinVectors E V i) (orthogonalResidual (W (t+J)) (hw (t+J))
        (coordinates (fun j=>Z (t+J) (Fin.addCases A B j)) (θ t)))=0 := by
  intro AA BB hw z NA NB eL vL _zL xL xB oldR oldE
  let src : Fin (a+1)→CentroidBlock m := Fin.addCases A B
  have ZE t : joinVectors (AA t) (BB t)=(fun i=>Z t (src i)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>joinVectors (AA t) (BB t) i=Z t (src i)) ?_ ?_ i <;> intros <;>
      simp only [joinVectors,Fin.addCases_left,Fin.addCases_right,AA,BB,src]
  have zp t i : 0<z t i := compact_weight_positive _ _
  have zg t i : z t i*NB t i=1 := compact_weight_profile_mass _ _
  have Bg i : good (B i) := by simpa only [Fin.addCases_right] using sg (Fin.natAdd a i)
  have Ag i : good (A i) := by simpa only [Fin.addCases_left] using sg (Fin.castAdd 1 i)
  have cap t i j : dot (AA t i) (BB t j)≤K := by
    apply fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (Ag i) (Bg j)
    intro xx
    have XX : src (Fin.castAdd 1 i)=src (Fin.natAdd a j) := by simpa only [src,Fin.addCases_left,Fin.addCases_right] using xx
    have V := congrArg Fin.val (dist XX)
    change i.val=a+j.val at V
    have I := i.isLt
    omega
  have zR i : RealConverges (fun t=>s t/z t i) 0 := by
    have Eq t : s t/z t i=s t*NB t i := by
      have H := zp t i
      have A := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show z t i≠0 by grind only)
      have B := AwgnFieldToolkit.div_mul_cancel (a:=1) (show z t i≠0 by grind only)
      have C := zg t i
      grind only
    simpa only [Eq] using fr.1 _ (Bg i)
  have VN i j : dot (W0 i) (V j)=0 := by
    simpa only [joinVectors,Fin.addCases_right] using EW i (Fin.natAdd h j)
  have vr i := raw_normal_compact_limit_preserved W W0 hw WI WL (fun t=>BB t i) (fun t=>z t i)
    (V i) (fun j=>VN j i) (vL i)
  obtain ⟨J,α',β,box,bp,bL,Nbound,tp,tm,ort,_⟩ := many_atom_prior_physical_reblend W hw E V EI AA BB α D g q z
    gp qp ap am zp eL vr x c cp anti xL gap room
  let Sh := fun (a : Nat→R) (c : R) (P : RealConverges a c)=>convergence_after_common_tail a c P J
  let raw : Nat→Fin (a+1)→R := fun t=>Fin.addCases (α' t) (β t)
  let total := fun t=>finSum (raw t)
  let θ := fun t i=>raw t i/total t
  let lam := fun t=>(1:R)/total t
  let mu := fun t=>β t 0/total t
  let old := fun t i=>α' t i/total t
  let fresh := fun t (_ : Fin 1)=>mu t
  let one : Nat→Fin 1→R := fun _ _=>1
  have totalP t : 0<total t := (Nbound t).1
  have lamP t : 0<lam t := inverse_positive_of_positive _ (totalP t)
  have muP t : 0<mu t := (dual_positive_quantities_nonzero _ _ (bp _ _) (totalP t)).2.2.2
  have oldEq t i : old t i=lam t*α' t i := by dsimp only [old,lam];grind only
  have oldP t i : 0<old t i := (dual_positive_quantities_nonzero _ _ (box t i).1 (totalP t)).2.2.2
  have cmp t i : lam t*α (t+J) i≤2*old t i ∧ old t i≤2*(lam t*α (t+J) i) := by
    have C := (box t i).2
    have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_left C.1 (le_of_lt (lamP t))
    have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left C.2 (le_of_lt (lamP t))
    rw [oldEq]
    grind only
  have roomQ i : RealConverges (fun t=>s t/(q t*α t i)) 0 :=
    nested_fine_room_product s g q (fun t=>α t i) gp qp (fun t=>ap t i) (oldR i) gap
  have eqM t : mu t/lam t=β t 0 := by
    have pn : total t≠0 := by have P:=totalP t;grind only
    have X := div_mul_cancel (a:=(1:R)) pn
    have Y := div_mul_cancel (a:=β t 0) pn
    have Q := div_mul_cancel (a:=mu t) (show lam t≠0 by have P:=lamP t;grind only)
    dsimp only [lam,mu] at Q
    have h := congrArg (fun x:R=>x*total t) Q
    grind only
  have ratio : RealConverges (fun t=>q (t+J)*(mu t/lam t)/z (t+J) 0) (c 0) := by
    simpa only [eqM] using bL 0
  have oldCap t i j (ne : i≠j) : dot (AA t i) (AA t j)≤K := by
    apply fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (Ag i) (Ag j)
    intro h
    have xx : src (Fin.castAdd 1 i)=src (Fin.castAdd 1 j) := by simpa only [src,Fin.addCases_left] using h
    exact ne (Fin.ext (congrArg (fun u : Fin (a+1)=>u.val) (dist xx)))
  have rate := retuned_merge_inherits_actual_entry_rates (fun t=>AA (t+J)) (fun t=>BB (t+J))
    (fun t=>α (t+J)) old one fresh (fun t=>s (t+J)) (fun t=>q (t+J)) (fun t=>z (t+J) 0) lam mu
    K (c 0) (L 0) (cp 0) (fun t=>qp _) (fun t=>zp _ 0) lamP muP (fun t=>ap _)
    (fun _ _=>by change (0:R)<1;grind only) oldP (fun t _=>muP t)
    (fun t=>am _) (fun t=>by simp only [one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero])
    cmp (fun t _=>by dsimp [fresh,one];have p:=muP t;grind only)
    (fun t=>oldCap _) (fun _ i j ne=>False.elim (ne (Subsingleton.elim i j))) (fun t=>cap _)
    (fun i j=>Sh _ _ (oldE i j))
    (fun i j=>by
      have e : i=j := Subsingleton.elim _ _
      subst j
      have z : (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (BB (t+J)) K i i*one t i/one t i)=(fun _=>0) := by
        funext t
        simp only [zeroSelfDeficit,ite_true,AwgnFieldToolkit.mul_zero,one]
        grind only
      rw [z]
      exact limit_const 0)
    (fun i=>Sh _ _ (roomQ i))
    (fun i=>by
      have e : i=0 := Subsingleton.elim _ _
      subst i
      simpa only [one,Lean.Grind.Semiring.mul_one] using Sh _ _ (zR 0))
    ratio (by
      have e t : coordinates (BB t) (one t)=BB t 0 := by
        funext j
        unfold coordinates
        simp only [one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
          AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
      have e' t : coordinates (BB (t+J)) (one t)=BB (t+J) 0 := by
        funext j
        unfold coordinates
        simp only [one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
          AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
      simpa only [e'] using Sh _ _ (xB 0))
  have θeq' t : θ t=Fin.addCases (m:=a) (n:=1) (old t) (fresh t) := by
    funext i
    refine Fin.addCases (motive:=fun i=>θ t i=Fin.addCases (old t) (fresh t) i) ?_ ?_ i
    · intro i; simp only [θ,raw,Fin.addCases_left,old]
    · intro i
      have e : i=0 := Subsingleton.elim _ _
      subst i
      simp only [θ,raw,Fin.addCases_right,fresh,mu]
  refine ⟨J,θ,tp,tm,?_,(fun t i=>by simpa only [ZE,θ,raw,total,src] using ort t i)⟩
  intro i j
  change RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (src l)) K i j*θ t j/θ t i) 0
  have ZZ t : (fun i=>Z (t+J) (src i))=
      (fun i=>Fin.addCases (motive:=fun _ : Fin (a+1)=>Fin d→R) (AA (t+J)) (BB (t+J)) i) := (ZE (t+J)).symm
  simpa only [ZZ,θeq'] using rate i j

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
