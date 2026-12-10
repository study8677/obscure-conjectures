import AWGNDegenerateThreePhysicalRows

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)

/-- Combining two row profiles away from the singleton. The scale ratio
is not required; the weighted singleton scale is compared to the
weighted source-pair scale. -/
theorem mixed_source_row_absolute (g h θ γ P Q c s N : R)
    (hθ : 0≤θ) (hγ : 0≤γ) (hs : 0≤s) (hN : 0≤N)
    (ga : realAbs g≤P*s*N) (hb : realAbs h≤Q*s*N)
    (control : γ*Q≤c*θ*P) :
    realAbs (θ*g+γ*h)≤((1+c)*θ*P)*s*N := by
  have G := realAbs_bounds g
  have H := realAbs_bounds h
  have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_left ga hθ
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hb hγ
  have F := AwgnFieldToolkit.mul_le_mul_of_nonneg_left G.2.1 hθ
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left G.2.2 hθ
  have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H.2.1 hγ
  have V := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H.2.2 hγ
  have O := AwgnFieldToolkit.mul_le_mul_of_nonneg_right control (AwgnFieldToolkit.mul_nonneg hs hN)
  exact multiscale_abs_of_box _ _ ⟨by grind,by grind⟩

theorem degenerate_negative_receiver_from_row_bounds {a f : Nat}
    (NA : Fin a→R) (NF : Fin f→R) (α : Fin a→R) (D : Fin a→R)
    (gA hA uA : Fin a→R) (gF hF uF : Fin f→R)
    (gB hB uB θ γ P Q c s LA Rr τ E L H N d EW : R)
    (hθ : 0≤θ) (hγ : 0≤γ) (hs : 0≤s) (hP : 0≤P) (hc : 0≤c)
    (hLA : 0≤LA) (hτ : 0≤τ) (hH : 0≤H) (hL : 0≤L)
    (nA : ∀ i,0≤NA i) (nF : ∀ j,0≤NF j) (hD : ∀ i,0≤D i)
    (control : γ*Q≤c*θ*P)
    (bal : ∀ i,NA i≤LA*α i)
    (ga : ∀ i,realAbs (gA i)≤P*s*NA i) (ha : ∀ i,realAbs (hA i)≤Q*s*NA i)
    (ufA : ∀ i,realAbs (uA i)≤s*D i)
    (gf : ∀ i,realAbs (gF i)≤P*s*NF i) (hf : ∀ i,realAbs (hF i)≤Q*s*NF i)
    (ufF : ∀ i,realAbs (uF i)≤Rr*s*NF i)
    (hE : θ*E≤L+γ*H) (gBt : realAbs gB≤τ*E+N) (hBt : realAbs hB≤L*H*s)
    (ufB : realAbs uB≤s*d)
    (hEA : θ*finSum (fun i=>α i*D i)≤EW) (hEB : γ*d≤EW) :
    realAbs
      ((finSum (fun i=>(θ*gA i+γ*hA i)*uA i)+(θ*gB+γ*hB)*uB)+
        finSum (fun j=>(θ*gF j+γ*hF j)*uF j))≤
      (((1+c)*P*s*s*LA)+(τ*H+L*H*s)*s)*EW+
        (τ*L+θ*N)*s*d+((1+c)*θ*P)*Rr*s*s*finSum (fun j=>NF j*NF j) := by
  let Pp := (1+c)*θ*P
  have PP : 0≤Pp := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (show 0≤1+c by grind) hθ) hP
  have XP : ∀ i,realAbs (θ*gA i+γ*hA i)≤Pp*s*NA i :=
    fun i=>mixed_source_row_absolute _ _ _ _ _ _ _ _ _ hθ hγ hs (nA i) (ga i) (ha i) control
  have YP : ∀ j,realAbs (θ*gF j+γ*hF j)≤Pp*s*NF j :=
    fun j=>mixed_source_row_absolute _ _ _ _ _ _ _ _ _ hθ hγ hs (nF j) (gf j) (hf j) control
  have A := profile_source_dot_bound NA α D (fun i=>θ*gA i+γ*hA i) uA Pp s LA
    hD PP hs bal XP ufA
  have B := degenerate_three_singleton_negative_error gB hB uB θ γ τ E L H s d N
    hθ hγ hτ hE gBt hBt ufB
  have F := profile_finite_dot_bound NF (fun j=>θ*gF j+γ*hF j) uF Pp Rr s YP ufF
  have X := realAbs_bounds (finSum (fun i=>(θ*gA i+γ*hA i)*uA i))
  have Y := realAbs_bounds ((θ*gB+γ*hB)*uB)
  have Z := realAbs_bounds (finSum (fun j=>(θ*gF j+γ*hF j)*uF j))
  have a0 := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (show 0≤1+c by grind) hP) hs)
    (AwgnFieldToolkit.mul_nonneg hs hLA)
  have b0 : 0≤(τ*H+L*H*s)*s := by
    have M := AwgnFieldToolkit.mul_nonneg hτ hH
    have N := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hL hH) hs
    exact AwgnFieldToolkit.mul_nonneg (by grind) hs
  have AA := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hEA a0
  have BB := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hEB b0
  dsimp [Pp] at *
  exact multiscale_abs_of_box _ _ ⟨by grind,by grind⟩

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
