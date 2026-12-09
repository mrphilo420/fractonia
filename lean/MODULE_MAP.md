# Module map

Generated from the 42 public content modules in the `Fractonia.lean` import closure; the root `Fractonia.lean` imports them. The artifact is organized by
topic; the table keeps the grouped module names. `imports` lists local
modules only.

## Groups

- **Core** — `GlynnCorrespondence`, `GlynnDeriv`, `GlynnDisks`, `GlynnEscape`, `GlynnFamily`, `GlynnFold`, `GlynnLog`, `GlynnLogZero`, `GlynnMultiplier`, `GlynnRational`, `GlynnSymmetry`, `GlynnZero`, `GlynnZeroFilled`, `ZoneOnePQ`.
- **Cusp** — `GlynnCusp`, `GlynnMisiurewicz`, `GlynnPostcritical`, `GlynnPostcriticalSet`.
- **Dimension** — `DimLowerBound`, `GlynnDimension`, `Ratio`, `ExponentLimits`, `ExponentLimitsGreen`, `ExponentLimitsLog`, `ExponentLimitsTail`, `ZeroArea`, `AbstractBounds`, `UnitCircleDimension`, `VoronoiCrescentPQ`.
- **Asymptotics** — `PadicGrowth`, `WaveLaw`, `WaveLawExt`.
- **Companions** — `Dendrite`, `ExternalDeps`, `JuliaCover`, `JuliaSymmetry`, `RiemannCover`, `RiemannSlice`, `Sheets`, `Uniformizer`, `UniformizerPQ`, `WriteupLemmas`.

The table below uses the grouped module names.

| module | local imports | main declarations |
|---|---|---|
| `Core.GlynnCorrespondence` | — | `BranchN`<br>`K`<br>`G`<br>`branchN_of_dvd`<br>`K_mono`<br>`branchN_of_principal`<br>`G_subset_K`<br>`K_nonempty_of_G_nonempty`<br>… (14 total) |
| `Core.GlynnDeriv` | `Core.GlynnLog` | `hasDerivAt_gLog`<br>`multiplier_at_fixed` |
| `Core.GlynnDisks` | `Core.GlynnCorrespondence`<br>`Core.GlynnLog` | `rpow_three_halves_eq_sqrt`<br>`branch_norm_le`<br>`log_branch_norm_le`<br>`log_disk_invariant`<br>`disk_subset_GLog`<br>`disk_subset_K`<br>`endpoint_radius`<br>`fixed_point_cubic`<br>`critParam_isMax`<br>`critParam_max`<br>`disk_subset_branch_GPq`<br>`dimH_GPq_eq_two`<br>dimH_GPq_three_halves_eq_two<br>`cpow_half_re_nonneg`<br>`disk_invariant_of_halfplane`<br>`glynnMapPq_three_halves_disk_real_neg`<br>`disk_subset_GPq_three_halves_real_neg`<br>`dimH_GPq_three_halves_eq_two_real_neg`<br>… (45 total) |
| `Core.GlynnEscape` | `Core.GlynnCorrespondence`<br>`Core.GlynnLog`<br>`Core.GlynnDisks` | `strictMono_f`<br>`one_step_lower`<br>`escape_growth`<br>`log_escape`<br>`branchN_lower`<br>`branch_lower`<br>`K_escape`<br>`exists_escape_radius`<br>… (9 total) |
| `Core.GlynnFamily` | — | `G`<br>`exponent_reduce`<br>`G_congr`<br>`G_three_n` |
| `Core.GlynnFold` | — | `below`<br>`f`<br>`FoldSystem`<br>`IsParabolic2Cycle`<br>`fold_conj`<br>`KrawczykFoldWitness`<br>`parabolic_cycle_of_witness` |
| `Core.GlynnLog` | `Core.GlynnCorrespondence` | `gLog`<br>`GLog`<br>`log_branch_spec`<br>`GLog_subset_K`<br>`K_nonempty_of_GLog` |
| `Core.GlynnLogZero` | `Core.GlynnLog`<br>`Dimension.GlynnDimension` | `exp_pi_div_three_I`<br>`exp_neg_pi_div_three_I`<br>`exp_pi_div_two_I`<br>`exp_neg_pi_div_two_I`<br>`cM_eq`<br>`cMfixed_eq`<br>`norm_cM`<br>`norm_cMfixed`<br>… (23 total) |
| `Core.GlynnMultiplier` | `Core.GlynnDeriv` | `norm_deriv_gLog`<br>`multiplier_fixed`<br>`attracting_iff`<br>`hasDerivAt_iterate_gLog`<br>`cycle_multiplier` |
| `Core.GlynnRational` | — | `exists_fixed_point` |
| `Core.GlynnSymmetry` | `Core.GlynnCorrespondence` | `K_omega_invariant`<br>`K_conj_invariant` |
| `Core.GlynnZero` | `Core.GlynnLog` | `norm_gLog_zero`<br>`rpow_three_halves`<br>`disk_subset_GLog_zero`<br>`GLog_zero_subset_disk`<br>`GLog_zero` |
| `Core.GlynnZeroFilled` | `Dimension.GlynnDimension`<br>`Core.GlynnLog`<br>`Core.GlynnZero` | `K_one_eq_Filled32`<br>`disk_subset_Filled32_zero`<br>`Filled32_zero_subset_disk`<br>`Filled32_zero`<br>`frontier_Filled32_zero`<br>`interior_Filled32_zero` |
| `Core.ZoneOnePQ` | `Core.GlynnDisks` | `gLogPq`<br>`Mpq`<br>`MpqPrin`<br>`MpqLog`<br>`rStar`<br>`cSn`<br>`cMax`<br>`mem_Mpq_iff_self_mem_Kpq`<br>`zone1_disk_subset_all`<br>`dimH_Kpq_eq_two`<br>`not_mem_Kpq_of_super_escape`<br>`exists_escape_radius_pq`<br>`isCompact_Kpq`<br>… (25 total) |
| `Cusp.GlynnCusp` | `Dimension.GlynnDimension`<br>`Core.GlynnLogZero`<br>`Core.GlynnZero`<br>`Core.GlynnEscape` | `sqrt3_sq_complex`<br>`cMfixed_sub_cM_sq`<br>`cM_cube`<br>`cMfixed_cube`<br>`norm_branch_sub`<br>`escape_branch`<br>`not_mem_Filled32_of_four_le`<br>`Filled32_eq_K_one`<br>`isCompact_Filled32_cM`<br>`isClosed_Filled32_cM`<br>`escaping_postcritical_not_mem`<br>… (14 total) |
| `Cusp.GlynnMisiurewicz` | — | `s`<br>`s_sq`<br>`c`<br>`cbar`<br>`t`<br>`tbar`<br>`w`<br>`Branch`<br>… (79 total) |
| `Cusp.GlynnPostcritical` | `Dimension.GlynnDimension`<br>`Cusp.GlynnCusp`<br>`Core.GlynnZero` | `e`<br>`A_sq`<br>`branch_roots`<br>`forward_orbit_trichotomy` |
| `Cusp.GlynnPostcriticalSet` | `Dimension.GlynnDimension`<br>`Cusp.GlynnCusp`<br>`Cusp.GlynnPostcritical` | `BoundedPostcritical`<br>`postOrbit`<br>`postOrbit_add_two`<br>`branch_zero`<br>`postOrbit_isOrbit`<br>`postOrbit_bounded`<br>`postOrbit_mem_Filled32`<br>`boundedPostcritical_subset`<br>… (20 total) |
| `Dimension.DimLowerBound` | `Dimension.GlynnDimension`<br>`Companions.ExternalDeps`<br>`Cusp.GlynnCusp` | `one_le_dimH_of_isPreconnected`<br>`one_le_dimH_filled32_cM` |
| `Dimension.GlynnDimension` | — | `Branch32`<br>`Branch64`<br>`branch32_to_branch64`<br>`factor_four_six`<br>`sqrt_sq`<br>`minus_branch`<br>`branch_label_zero`<br>`branch_label_one`<br>… (76 total) |
| `Dimension.Ratio` | — | `real_of_tendsto_ratio` |
| `Dimension.ExponentLimits` | `Asymptotics.WaveLaw` | `envelope_tendsto_zero_of_lt_one`<br>`wave_tendsto_zero_of_lt_one`<br>`envelope_tendsto_atTop_of_gt_one`<br>`wave_tendsto_atTop_of_gt_one`<br>`envelope_tendsto_zero_atBot_of_gt_one`<br>`envelope_tendsto_atBot_of_lt_one`<br>`cos_nat_mul_pi_not_tendsto`<br>`wave_circle_no_limit`<br>… (17 total) |
| `Dimension.ExponentLimitsGreen` | — | `abs_log_one_add_re_sub_le`<br>`abs_log_one_add_re_sub_le_of_half`<br>`chabauty_qZ_finite` |
| `Dimension.ExponentLimitsLog` | `Dimension.GlynnDimension`<br>`Core.GlynnLog`<br>`Asymptotics.WaveLawExt` | `cos_two_pi_div_three`<br>`sin_two_pi_div_three`<br>`omega_eq_exp`<br>`omega_arg`<br>`omega_log`<br>`omega_cpow_three_halves`<br>`log_branch_anticommutes`<br>`gLog_anticommutes`<br>… (9 total) |
| `Dimension.ZeroArea` | — | `measure_zero_of_lintegral_decay`<br>`iterate_le_of_super_solution`<br>`area_eq_zero_of_super_solution` |
| `Dimension.AbstractBounds` | — | `rpow_le_inv_rpow_mul_sq`<br>`sum_rpow_le_const_mul_sum_sq`<br>`dimH_le_of_cover_decay`<br>`Filled32_subset_ball_four` |
| `Dimension.UnitCircleDimension` | — | `dimH_unitCircle` |
| `Dimension.VoronoiCrescentPQ` | `Core.ZoneOnePQ` | `crescent_wedge_ineq`<br>`abs_arg_lt_of_wedge`<br>`crescentAll_eq_crescentTwo`<br>`crescent_sibling_escape`<br>`psiBranch_spec`<br>`psiBranch_inj`<br>`psiBranch_disjoint` |
| `Dimension.ExponentLimitsTail` | `Asymptotics.WaveLawExt` | `R0`<br>`Cconst`<br>`error_exponent_three_halves`<br>`R0_three_halves`<br>`Cconst_nonneg`<br>`green_tail_exp_bound`<br>`tsum_green_tail_weights`<br>`green_tail_tsum_bound` |
| `Asymptotics.PadicGrowth` | — | `add_eq_left_of_lt`<br>`padic_growth` |
| `Asymptotics.WaveLaw` | `Companions.Sheets`<br>`Dimension.GlynnDimension` | `height`<br>`polarLaplacian`<br>`deriv_rpow_mul_const`<br>`deriv2_rpow_mul_const`<br>`deriv_cos_mul_const`<br>`deriv2_cos_mul_const`<br>`polarLaplacian_rpow_cos`<br>`height_eq_div`<br>… (35 total) |
| `Asymptotics.WaveLawExt` | `Asymptotics.WaveLaw` | `waveLog`<br>`waveLog_harmonic`<br>`exp_add_two_pi_I`<br>`exp_two_pi_mul_I_eq_one_iff`<br>`exp_succ_mul`<br>`IsChain`<br>`ChainBdd`<br>`KExists`<br>… (23 total) |
| `Companions.Dendrite` | — | `IsArcBetween`<br>`IsDendrite`<br>`IsContinuum`<br>`IsDendrite.subset_of_isArcBetween_of_isPreconnected`<br>`IsDendrite.isPreconnected_inter`<br>`IsDendrite.isConnected_inter`<br>`IsDendrite.isContinuum_inter` |
| `Companions.ExternalDeps` | `Dimension.GlynnDimension`<br>`Cusp.GlynnCusp` | `siqueira_J_eq_K_boundary_cM`<br>`boundary_form_iff_interior_empty`<br>`glynn_subset_julia_cM`<br>`filled32_connected_cM`<br>`interior_filled32_cM_empty`<br>`glynn_interior_empty_cM`<br>`glynn_ind_le_one_cM`<br>`dim000_cM` |
| `Companions.JuliaCover` | `Companions.RiemannCover` | `JuliaSurface`<br>`JuliaSurface.base`<br>`JuliaSurface.sheet`<br>`juliaMap`<br>`juliaMap_continuous`<br>`juliaMap_injective`<br>`juliaMap_surjective`<br>`juliaSurface_connected`<br>… (16 total) |
| `Companions.JuliaSymmetry` | — | `JuliaFilled`<br>`JuliaSet`<br>`orbitBounded_tail`<br>`juliaFilled_neg`<br>`juliaFilled_eq_neg`<br>`juliaSet_neg`<br>`escapeRadius`<br>`one_step_growth`<br>… (12 total) |
| `Companions.RiemannCover` | — | `Surface`<br>`surfaceMap`<br>`surfaceMap_continuous`<br>`exists_unit_of_pow_eq`<br>`surfaceMap_surjective`<br>`surface_connected`<br>`SurfaceBar`<br>`SurfaceBar.base`<br>… (21 total) |
| `Companions.RiemannSlice` | — | `branchAngle`<br>`branch`<br>`principalValue`<br>`graphPoint`<br>`baseProj`<br>`sheet`<br>`baseProj_sheet`<br>`branch_add_q`<br>… (19 total) |
| `Companions.Sheets` | — | `phase`<br>`phase_period`<br>`phase_injective`<br>`sheet_period` |
| `Companions.Uniformizer` | — | `Sigma`<br>`phi`<br>`phi_injective`<br>`phi_surjective`<br>`phi_bijective`<br>`T`<br>`phi_equivariant`<br>`T_mul`<br>`T_one`<br>`T_six`<br>`T_eq_self` |
| `Companions.UniformizerPQ` | `Core.GlynnDisks` | `SigmaPQ`<br>`phiPQ`<br>`phiPQ_bijective`<br>`phiPQ_equivariant`<br>`TPQ_mul`<br>`TPQ_one`<br>`TPQ_eq_self`<br>`Kpq_rotate_p`<br>`branch_sibling_q`<br>`Kpq_param_rotate`<br>`Kpq_param_conj`<br>`Kpq_odd_odd_neg`<br>`curve_parameter_rotate`<br>`multibrot_parameter_rotate`<br>`multibrot_critical_orbit_rotate` |
| `Companions.WriteupLemmas` | `Core.GlynnDisks` | `sqrt_eq_of_sq`<br>`glynnMapPq_eq_of_sq`<br>`differentiableAt_glynnMapPq`<br>`deriv_glynnMapPq`<br>`norm_deriv_glynnMapPq`<br>`re_mem_of_disk`<br>`im_mem_of_disk`<br>`im_cube_pos_of_box`<br>`im_cube_pos_of_disk`<br>`norm_le_of_disk`<br>`disk_subset_GPq_of_bounds`<br>`disk_subset_GPq_concrete` |

| `Transversality.Core` | — | `D`<br>`V`<br>`V_zero`<br>`V_succ`<br>`factorization` |
| `Transversality.Integrality` | `Transversality.Core` | `exists_int_of_neg`<br>`int_step`<br>`integrality` |
| `Transversality.Main` | `Transversality.Core`<br>`Transversality.Integrality` | `small_derivative`<br>`unit_congruence`<br>`transversality_core` |
| `Transversality.CyclotomicNorm` | — | `eval_one_cyclotomic_not_prime_pow`<br>`eval_one_cyclotomic_prime_pow`<br>`norm_sub_one_eq_eval`<br>`norm_sub_one_eq_one_of_not_prime_pow`<br>`norm_sub_one_eq_prime_of_prime_pow`<br>`associated_sub_one_of_primitiveRoots` |
| `Transversality.NormValuation` | — | `idealVal`<br>`idealVal_mul`<br>`idealVal_pow`<br>`idealVal_natCast_eq_ramificationIdxNat`<br>`padicValNat_natAbs_norm_eq_sum_inertiaDegNat`<br>`padicValNat_natAbs_norm_eq_of_unique_prime` |
| `Transversality.CyclotomicPrime` | `Transversality.CyclotomicNorm`<br>`Transversality.NormValuation` | `primesOverNat_eq_singleton_of_ncard`<br>`cyclotomic_prime_power_valuation_of_norm`<br>`cyclotomic_prime_power_valuation`<br>`cyclotomic_prime_power_valuation_two`<br>`cyclotomic_prime_valuation` |
| `Transversality.CyclotomicPrimeTransfer` | `Transversality.CyclotomicPrime`<br>`Transversality.NormValuation` | `idealValOfSpan_algebraMap`<br>`NumberField.idealVal_algebraMap`<br>`NumberField.idealVal_algebraMap_lt`<br>`exists_heightOneSpectrum_over_of_dvd`<br>`cyclotomic_prime_valuation_numberField` |
| `Transversality.P2QEtaMinusOne` | — | `no_root_of_unity_quadratic`<br>`p2q_eta_minus_one_derivative_ne_zero` |
| `Dimension.Freeness` | — | `fpSum`<br>`fpSum_append`<br>`digit_eq_of_dvd_sub`<br>`fingerprint_injective` |
