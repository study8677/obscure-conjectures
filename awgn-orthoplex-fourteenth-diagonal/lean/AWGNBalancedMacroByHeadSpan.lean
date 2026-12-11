import AWGNMacroScoreTransfer
import AWGNExactHyperplaneCompression
import AWGNSelectedMacroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)
open AwgnBisection (StrictSteps)

/-- A balanced projected aggregate lies in a moving hyperplane, and can be
finite or divergent. In the first case include the aggregate as a site. In
the second, its polar direction saves a dimension after deleting the site.
Both branches produce the same quadratic edge count. -/
theorem balanced_macro_selection_with_fixed_head_span {f d n : Nat}
    (A : Nat→Fin f→Fin (f+(d+2))→R)
    (A0 : Fin f→Fin (f+(d+2))→R)
    (AL : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j))
    (AZ : ∀ q : Fin (f+(d+2))→R,(∀ i,dot (A0 i) q=0)→∀ i,q (Fin.castAdd (d+2) i)=0)
    (P p U : Nat→Fin (f+(d+2))→R) (Y F : Nat→Fin n→Fin (f+(d+2))→R)
    (e : Fin (f+(d+2))→R) (z : Fin n→Fin (f+(d+2))→R)
    (he : ∀ j,RealConverges (fun t=>p t j) (e j)) (ep : 0<dot e e)
    (perp : ∀ t,dot (p t) (P t)=0) (zf : ∀ i,dot e (z i)=0)
    (PA : ∀ t i,dot (A t i) (P t)=0)
    (eh : ∀ i : Fin f,e (Fin.castAdd (d+2) i)=0)
    (zh : ∀ j (i : Fin f),z j (Fin.castAdd (d+2) i)=0)
    (hY : ∀ i j,RealConverges (fun t=>Y t i j) (z i j))
    (hF : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (a b : Nat→R) (K : R)
    (ha : RealConverges a 0) (hb : RealConverges b 0)
    (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t)
    (cap : ∀ t i,dot (U t) (F t i)≤K)
    (err : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (Y t i))≤
       a t*(K-dot (U t) (F t i))+b t) :
    let M : Nat→Fin (n+1)→Fin (f+(d+2))→R := fun t=>Fin.cases (U t) (F t)
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      ∃ E : List (Fin (n+1)×Fin (n+1)), (n-d)*(n-d-1)≤2*E.length ∧ NoMixedOrientation E ∧
        (∀ x∈E,x.1≠x.2) ∧ ∃ s : Fin (n+1)×Fin (n+1)→R,
        (∀ x∈E,RealConverges (fun t=>dot (M (σ t) x.1) (M (σ t) x.2)) (s x)) ∧
        0≤realListSum E s := by
  classical
  intro M
  let X : Nat→Fin 1→Fin (f+(d+2))→R := fun t _=>P t
  obtain ⟨σ,hσ,ω,v,box,wL,vL,mass,_,finite⟩ := simultaneous_compact_mixed_scale X
  let w := fun t=>compactSiteWeight (X (σ t)) (0:Fin 1)
  have wn t : 0≤w t := AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)
  have El j := limit_along_strict_steps _ _ (he j) σ hσ
  have Yl i j := limit_along_strict_steps _ _ (hY i j) σ hσ
  have Fl i j := limit_along_strict_steps _ _ (hF i j) σ hσ
  have al := limit_along_strict_steps _ _ ha σ hσ
  have bl := limit_along_strict_steps _ _ hb σ hσ
  let headZero := fun (q : Fin (f+(d+2))→R)=>∀ i : Fin f,q (Fin.castAdd (d+2) i)=0
  let tail := fun (q : Fin (f+(d+2))→R) (i : Fin (d+2))=>q (Fin.natAdd f i)
  have tailDot x y (hx : headZero x) : dot (tail x) (tail y)=dot x y := by
    unfold dot
    rw [AwgnFieldProjection.finSum_partition (m:=f) (k:=d+2)]
    have H : (fun j : Fin f=>x (Fin.castAdd (d+2) j)*y (Fin.castAdd (d+2) j))=fun _=>0 := by
      funext j
      rw [hx j,AwgnFieldToolkit.zero_mul]
    rw [H,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  obtain ⟨Q',hQ'⟩ := exact_hyperplane_compression (tail e) (by rw [tailDot e e eh];exact ep)
  let Q := fun x=>Q' (tail x)
  have hQ x y (hx : dot e x=0) (hy : dot e y=0) (xh : headZero x) :
      dot (Q x) (Q y)=dot x y := by
    unfold Q
    rw [hQ' _ _ (by rwa [tailDot _ _ eh]) (by rwa [tailDot _ _ eh]),tailDot _ _ xh]
  have head_lim (b : Nat→R) (q : Fin (f+(d+2))→R)
      (hq : ∀ j,RealConverges (fun t=>b t*P (σ t) j) (q j)) : headZero q := by
    apply AZ q
    intro i
    have H := limit_dot _ _ _ _ (fun j=>limit_along_strict_steps _ _ (AL i j) σ hσ) hq
    have eq : (fun t=>dot (A (σ t) i) (fun j=>b t*P (σ t) j))=(fun _=>0) := by
      funext t
      rw [dot_scale_right_real,PA,AwgnFieldToolkit.mul_zero]
    rw [eq] at H
    exact limit_unique _ _ _ H (limit_const 0)
  have ortho q (hq : ∀ j,RealConverges (fun t=>w t*P (σ t) j) (q j)) : dot e q=0 := by
    have H := limit_dot _ _ _ _ El hq
    have eq : (fun t=>dot (p (σ t)) (fun j=>w t*P (σ t) j))=(fun _=>0) := by
      funext t
      rw [dot_scale_right_real,perp,AwgnFieldToolkit.mul_zero]
    rw [eq] at H
    exact limit_unique _ _ _ H (limit_const 0)
  refine ⟨σ,hσ,?_⟩
  by_cases h : 0<ω 0
  · let q := fun j=>v 0 j/ω 0
    have ql j : RealConverges (fun t=>P (σ t) j) (q j) := finite 0 h j
    have qo : dot e q=0 := by
      have H := limit_dot _ _ _ _ El ql
      have eq : (fun t=>dot (p (σ t)) (P (σ t)))=(fun _=>0) := funext (fun t=>perp (σ t))
      rw [eq] at H
      exact limit_unique _ _ _ H (limit_const 0)
    have qh : headZero q := by
      apply head_lim (fun _=>1)
      intro j
      simpa only [Lean.Grind.Semiring.one_mul] using ql j
    let Z : Fin (n+1)→Fin (f+(d+2))→R := Fin.cases q z
    have Zh (i : Fin (n+1)) : headZero (Z i) := Fin.cases qh zh i
    have Zo (i : Fin (n+1)) : dot e (Z i)=0 := Fin.cases qo zf i
    obtain ⟨E,C,D,N,_,S⟩ := all_dimensions_pair_selector (fun i=>Q (Z i))
      (List.finRange (n+1)) (List.nodup_finRange _)
    have cE : n-d=(n+1)-(d+1) := by omega
    rw [List.length_finRange,←cE] at C
    refine ⟨E,C,D,N,fun x=>dot (Z x.1) (Z x.2),?_,?_⟩
    · have cross i : RealConverges (fun t=>dot (U (σ t)) (F (σ t) i)) (dot q (z i)) :=
        raw_score_limit_of_projected K _ al bl (fun t=>a0 (σ t)) (fun t=>b0 (σ t))
          (fun t=>cap (σ t) i) (limit_dot _ _ _ _ ql (Yl i)) (fun t=>err (σ t) i)
      intro x hx
      have hn := N x hx
      rcases x with ⟨i,j⟩
      revert hn
      refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · intro H; exact False.elim (H rfl)
      · intro _; simpa [M,Z] using cross j
      · intro _
        simpa only [M,Z,Fin.cases_succ,Fin.cases_zero,dot_comm _ (U _),dot_comm (z i) q] using cross i
      · intro _; simpa [M,Z] using limit_dot _ _ _ _ (Fl i) (Fl j)
    · have Eq : (fun x : Fin (n+1)×Fin (n+1)=>dot (Q (Z x.1)) (Q (Z x.2))) =
          (fun x=>dot (Z x.1) (Z x.2)) := funext (fun x=>hQ _ _ (Zo x.1) (Zo x.2) (Zh x.1))
      rwa [Eq] at S
  · have wZ : ω 0=0 := by have A:=(box 0).1; grind only
    have vl : ∀ j,RealConverges (fun t=>w t*P (σ t) j) (v 0 j) := vL 0
    have vo := ortho (v 0) vl
    have vh := head_lim w (v 0) vl
    have vpos : 0<dot (v 0) (v 0) := by
      have A := mass 0
      rw [wZ,AwgnFieldToolkit.zero_add] at A
      have B := AwgnFieldProjection.dot_self_nonneg (v 0)
      by_cases H : dot (v 0) (v 0)=0
      · have V0 := AwgnFieldProjection.dot_self_eq_zero (v 0) H
        rw [funext V0] at A
        simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at A
        grind only
      · grind only
    have polar i : dot (v 0) (z i)≤0 := by
      have H := limit_dot _ _ _ _ vl (Yl i)
      have Eq : (fun t=>dot (fun j=>w t*P (σ t) j) (Y (σ t) i))=
          (fun t=>w t*dot (P (σ t)) (Y (σ t) i)) := by
        funext t; rw [dot_scale_left_real]
      rw [Eq] at H
      have W := wL 0
      rw [wZ] at W
      exact normalized_projected_score_nonpositive K _ al bl wn W (fun t=>cap (σ t) i) H (fun t=>err (σ t) i)
    let q := Q (v 0)
    let y := fun i=>Q (z i)
    have qs : 0<dot q q := by rw [hQ _ _ vo vo vh]; exact vpos
    have qn : 0<dot (fun j=> -q j) (fun j=> -q j) := by
      have H : (fun j=> -q j)=(fun j=>(-1:R)*q j) := by funext j;grind only
      rw [H,dot_scale_left_real,dot_scale_right_real]
      grind only
    have side i : 0≤dot (fun j=> -q j) (y i) := by
      have H : (fun j=> -q j)=(fun j=>(-1:R)*q j) := by funext j;grind only
      rw [H,dot_scale_left_real,hQ _ _ vo (zf i) vh]
      have P := polar i
      grind only
    obtain ⟨y',hy'⟩ := halfspace_projection_dot_le y (List.finRange n) _ qn (fun i _=>side i)
    obtain ⟨E,C,D,N,mem,S⟩ := all_dimensions_pair_selector y' (List.finRange n) (List.nodup_finRange _)
    rw [List.length_finRange] at C
    let push := fun x : Fin n×Fin n=>(x.1.succ,x.2.succ)
    let G := E.map push
    have GD : NoMixedOrientation G := by
      apply List.pairwise_map.mpr
      apply D.imp
      intro x y H
      constructor
      · intro A
        apply H.1
        exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst A)) (Fin.succ_inj.mp (congrArg Prod.snd A))
      · intro A
        apply H.2
        exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst A)) (Fin.succ_inj.mp (congrArg Prod.snd A))
    let Z : Fin (n+1)→Fin (f+(d+2))→R := Fin.cases (fun _=>0) z
    refine ⟨G,by simpa [G] using C,GD,?_,fun x=>dot (Z x.1) (Z x.2),?_,?_⟩
    · intro x xG
      obtain ⟨i,im,rfl⟩ := List.mem_map.mp xG
      exact fun H=>N i im (Fin.succ_inj.mp H)
    · intro x xG
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp xG
      simpa [M,Z,push] using limit_dot _ _ _ _ (Fl i.1) (Fl i.2)
    · have A : 0≤realListSum E (fun x=>dot (z x.1) (z x.2)) := by
        apply AwgnFieldToolkit.le_trans S
        apply real_list_sum_mono
        intro x hx
        have B := hy' _ (mem _ hx).1 _ (mem _ hx).2
        rwa [hQ _ _ (zf x.1) (zf x.2) (zh x.1)] at B
      simpa only [G,realListSum,List.map_map,Function.comp_def,push,Z,Fin.cases_succ] using A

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
