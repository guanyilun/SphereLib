# Provenance of the machine-found proofs

The modules under `*/Internal/` were found by a team of language-model agents working from statements and
blueprints written by an orchestrator (2026-11-30 to 2026-12-03), each checked by Lean and re-checked
independently.  This table maps each module to the node of the proof graph that produced it and to the module
name under which it was first staged, so that the agents' records can be found.  Nothing here is needed to read
or check the proofs.

| module | node | staged as |
|---|---|---|
| `SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices` | P109 | `SphereLib.Staging.lean_service.P109` |
| `SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof` | P109 | `SphereLib.Staging.lean_service.P109_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder` | P095 | `SphereLib.Staging.lean_service.P095` |
| `SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder.Proof` | P095 | `SphereLib.Staging.lean_service.P095_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof` | P094 | `SphereLib.Staging.lean_service.P094_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionPowers.Proof` | P101 | `SphereLib.Staging.lean_service.P101_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution` | P102 | `SphereLib.Staging.lean_service.P102` |
| `SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution.Proof` | P102 | `SphereLib.Staging.lean_service.P102_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.FourierIdentity` | P096 | `SphereLib.Staging.lean_service.P096` |
| `SphereLib.Analysis.Internal.CarlemanMoments.FourierIdentity.Proof` | P096 | `SphereLib.Staging.lean_service.P096_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.FourierInversion.Proof` | P112 | `SphereLib.Staging.lean_service.P112_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.OddOrders.Proof` | P103 | `SphereLib.Staging.lean_service.P103_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.Proof` | CARL | `SphereLib.Staging.lean_service.CARL_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.SechIntegrable.Proof` | P098 | `SphereLib.Staging.lean_service.P098_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.SliceFormula` | P099 | `SphereLib.Staging.lean_service.P099` |
| `SphereLib.Analysis.Internal.CarlemanMoments.SliceFormula.Proof` | P099 | `SphereLib.Staging.lean_service.P099_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay` | P100 | `SphereLib.Staging.lean_service.P100` |
| `SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay.Proof` | P100 | `SphereLib.Staging.lean_service.P100_whole` |
| `SphereLib.Analysis.Internal.CarlemanMoments.TriangularFibre.Proof` | P122 | `SphereLib.Staging.lean_service.P122_whole` |
| `SphereLib.Analysis.Internal.CyclicTelescoping` | CYCTEL | `SphereLib.Staging.lean_service.CYCTEL` |
| `SphereLib.Analysis.Internal.CyclicTelescoping.Proof` | CYCTEL | `SphereLib.Staging.lean_service.CYCTEL_whole` |
| `SphereLib.Analysis.Internal.HilbertInequality.Proof` | HILB | `SphereLib.Staging.lean_service.HILB_whole` |
| `SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals` | P131 | `SphereLib.Staging.lean_service.P131` |
| `SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals.Proof` | P131 | `SphereLib.Staging.lean_service.P131_whole` |
| `SphereLib.Analysis.Internal.KernelTransport.Proof` | TRANSPORT | `SphereLib.Staging.lean_service.TRANSPORT_whole` |
| `SphereLib.Analysis.Internal.KernelTransport.WeightedComposition` | P157 | `SphereLib.Staging.lean_service.P157` |
| `SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.Proof` | P157 | `SphereLib.Staging.lean_service.P157_whole` |
| `SphereLib.Analysis.Internal.MomentsToCount` | MCOUNT | `SphereLib.Staging.lean_service.MCOUNT` |
| `SphereLib.Analysis.Internal.MomentsToCount.PolynomialTests.Proof` | P083 | `SphereLib.Staging.lean_service.P083_whole` |
| `SphereLib.Analysis.Internal.MomentsToCount.Proof` | MCOUNT | `SphereLib.Staging.lean_service.MCOUNT_whole` |
| `SphereLib.Analysis.Internal.MomentsToCount.Squeeze.Proof` | P087 | `SphereLib.Staging.lean_service.P087_whole` |
| `SphereLib.Analysis.Internal.OscillatoryBound.Proof` | OSC | `SphereLib.Staging.lean_service.OSC_whole` |
| `SphereLib.Analysis.Internal.SechIntegrals.Proof` | SECHB | `SphereLib.Staging.lean_service.SECHB_whole` |
| `SphereLib.Analysis.Internal.SymmetricMomentsToCount` | MSYM | `SphereLib.Staging.lean_service.MSYM` |
| `SphereLib.Analysis.Internal.SymmetricMomentsToCount.Proof` | MSYM | `SphereLib.Staging.lean_service.MSYM_whole` |
| `SphereLib.Slepian.Internal.AllCaps` | RLAW | `SphereLib.Staging.lean_service.RLAW` |
| `SphereLib.Slepian.Internal.AllCaps.Proof` | RLAW | `SphereLib.Staging.lean_service.RLAW_whole` |
| `SphereLib.Slepian.Internal.BulkCountLaw` | SYMCOUNT | `SphereLib.Staging.lean_service.SYMCOUNT` |
| `SphereLib.Slepian.Internal.BulkCountLaw.Proof` | SYMCOUNT | `SphereLib.Staging.lean_service.SYMCOUNT_whole` |
| `SphereLib.Slepian.Internal.BulkMomentLaw` | SYMLAW | `SphereLib.Staging.lean_service.SYMLAW` |
| `SphereLib.Slepian.Internal.BulkMomentLaw.Proof` | SYMLAW | `SphereLib.Staging.lean_service.SYMLAW_whole` |
| `SphereLib.Slepian.Internal.BulkVariance` | T3 | `SphereLib.Staging.lean_service.T3` |
| `SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase` | H3AP | `SphereLib.Staging.lean_service.H3AP` |
| `SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Assemble` | H3AP | `SphereLib.Staging.lean_service.H3AP_ap_assemble` |
| `SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Coeff` | H3AP | `SphereLib.Staging.lean_service.H3AP_ap_coeff` |
| `SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs` | H3AP | `SphereLib.Staging.lean_service.H3APDefs` |
| `SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Pointwise` | H3AP | `SphereLib.Staging.lean_service.H3AP_ap_pointwise` |
| `SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Primitive` | H3AP | `SphereLib.Staging.lean_service.H3AP_ap_primitive` |
| `SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.QGap` | H3AP | `SphereLib.Staging.lean_service.H3AP_ap_q_gap` |
| `SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Ratio` | H3AP | `SphereLib.Staging.lean_service.H3AP_ap_ratio` |
| `SphereLib.Slepian.Internal.BulkVariance.AdjacentPhaseStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_adjacent_phase` |
| `SphereLib.Slepian.Internal.BulkVariance.AngularEquation` | T3 | `SphereLib.Staging.lean_service.T3_t3_angular_equation` |
| `SphereLib.Slepian.Internal.BulkVariance.BinomialRate` | T3 | `SphereLib.Staging.lean_service.T3_t3_binomial_rate` |
| `SphereLib.Slepian.Internal.BulkVariance.BlockCross` | T3 | `SphereLib.Staging.lean_service.T3_t3_block_cross` |
| `SphereLib.Slepian.Internal.BulkVariance.CdTelescope` | T3 | `SphereLib.Staging.lean_service.T3_t3_cd_telescope` |
| `SphereLib.Slepian.Internal.BulkVariance.ChooseCollar` | T3 | `SphereLib.Staging.lean_service.T3_t3_choose_collar` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarError` | H3CE | `SphereLib.Staging.lean_service.H3CE` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble` | H3CE | `SphereLib.Staging.lean_service.H3CE_ce_assemble` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs` | H3CE | `SphereLib.Staging.lean_service.H3CEDefs` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarError.Dominating` | H3CE | `SphereLib.Staging.lean_service.H3CE_ce_dominating` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarError.ModelBounds` | H3CE | `SphereLib.Staging.lean_service.H3CE_ce_model_bounds` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarError.Pointwise` | H3CE | `SphereLib.Staging.lean_service.H3CE_ce_pointwise` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarErrorStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_collar_error` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarRegularity` | H3CR | `SphereLib.Staging.lean_service.H3CR` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Assemble` | H3CR | `SphereLib.Staging.lean_service.H3CR_cr_assemble` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Bounds` | H3CR | `SphereLib.Staging.lean_service.H3CR_cr_bounds` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs` | H3CR | `SphereLib.Staging.lean_service.H3CRDefs` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Derivs` | H3CR | `SphereLib.Staging.lean_service.H3CR_cr_derivs` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Ratio` | H3CR | `SphereLib.Staging.lean_service.H3CR_cr_ratio` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Smooth` | H3CR | `SphereLib.Staging.lean_service.H3CR_cr_smooth` |
| `SphereLib.Slepian.Internal.BulkVariance.CollarRegularityStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_collar_regularity` |
| `SphereLib.Slepian.Internal.BulkVariance.Defs` | T3 | `SphereLib.Staging.lean_service.T3Defs` |
| `SphereLib.Slepian.Internal.BulkVariance.DifferentiateOde` | T3 | `SphereLib.Staging.lean_service.T3_t3_differentiate_ode` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorStirling` | H3ES | `SphereLib.Staging.lean_service.H3ES` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Assemble` | H3ES | `SphereLib.Staging.lean_service.H3ES_es_assemble` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs` | H3ES | `SphereLib.Staging.lean_service.H3ESDefs` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Even` | H3ES | `SphereLib.Staging.lean_service.H3ES_es_even` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Model` | H3ES | `SphereLib.Staging.lean_service.H3ES_es_model` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Odd` | H3ES | `SphereLib.Staging.lean_service.H3ES_es_odd` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.SqrtComparison.Proof` | P054 | `SphereLib.Staging.lean_service.P054_whole` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorStirlingStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_equator_stirling` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorValues` | H3EV | `SphereLib.Staging.lean_service.H3EV` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Assemble` | H3EV | `SphereLib.Staging.lean_service.H3EV_ev_assemble` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs` | H3EV | `SphereLib.Staging.lean_service.H3EVDefs` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorValues.DerivativeRelation` | H3EV | `SphereLib.Staging.lean_service.H3EV_ev_derivative_relation` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Normalize` | H3EV | `SphereLib.Staging.lean_service.H3EV_ev_normalize` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity` | H3EV | `SphereLib.Staging.lean_service.H3EV_ev_parity` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorValues.TDerivative` | H3EV | `SphereLib.Staging.lean_service.H3EV_ev_t_derivative` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Value` | H3EV | `SphereLib.Staging.lean_service.H3EV_ev_value` |
| `SphereLib.Slepian.Internal.BulkVariance.EquatorValuesStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_equator_values` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelCore` | T3 | `SphereLib.Staging.lean_service.T3_t3_kernel_core` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelFar` | T3 | `SphereLib.Staging.lean_service.T3_t3_kernel_far` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell` | H3KS | `SphereLib.Staging.lean_service.H3KS` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.Adjacent` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_adjacent` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.Assemble` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_assemble` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs` | H3KS | `SphereLib.Staging.lean_service.H3KSDefs` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.Denominator` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_denominator` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.GapLipschitz` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_gap_lipschitz` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.ModelCompare` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_model_compare` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.Numerator` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_numerator` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.Ratio` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_ratio` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.SinGap` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_sin_gap` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.Trig` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_trig` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShell.WkbNumerator` | H3KS | `SphereLib.Staging.lean_service.H3KS_ks_wkb_numerator` |
| `SphereLib.Slepian.Internal.BulkVariance.KernelShellStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_kernel_shell` |
| `SphereLib.Slepian.Internal.BulkVariance.OpticalSubstitution` | T3 | `SphereLib.Staging.lean_service.T3_t3_optical_substitution` |
| `SphereLib.Slepian.Internal.BulkVariance.Orthogonality` | T3 | `SphereLib.Staging.lean_service.T3_t3_orthogonality` |
| `SphereLib.Slepian.Internal.BulkVariance.PolynomialOde` | T3 | `SphereLib.Staging.lean_service.T3_t3_polynomial_ode` |
| `SphereLib.Slepian.Internal.BulkVariance.SincLog` | H3SL | `SphereLib.Staging.lean_service.H3SL` |
| `SphereLib.Slepian.Internal.BulkVariance.SincLog.Assemble` | H3SL | `SphereLib.Staging.lean_service.H3SL_sl_assemble` |
| `SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs` | H3SL | `SphereLib.Staging.lean_service.H3SLDefs` |
| `SphereLib.Slepian.Internal.BulkVariance.SincLog.LogShift` | H3SL | `SphereLib.Staging.lean_service.H3SL_sl_log_shift` |
| `SphereLib.Slepian.Internal.BulkVariance.SincLog.Sandwich` | H3SL | `SphereLib.Staging.lean_service.H3SL_sl_sandwich` |
| `SphereLib.Slepian.Internal.BulkVariance.SincLog.Sin2Log` | H3SL | `SphereLib.Staging.lean_service.H3SL_sl_sin2_log` |
| `SphereLib.Slepian.Internal.BulkVariance.SincLog.SquareApply` | H3SL | `SphereLib.Staging.lean_service.H3SL_sl_square_apply` |
| `SphereLib.Slepian.Internal.BulkVariance.SincLogStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_sinc_log` |
| `SphereLib.Slepian.Internal.BulkVariance.SquareFormula` | T3 | `SphereLib.Staging.lean_service.T3_t3_square_formula` |
| `SphereLib.Slepian.Internal.BulkVariance.ThreeTerm` | H3TT | `SphereLib.Staging.lean_service.H3TT` |
| `SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.Algebra` | H3TT | `SphereLib.Staging.lean_service.H3TT_tt_algebra` |
| `SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.Assoc` | H3TT | `SphereLib.Staging.lean_service.H3TT_tt_assoc` |
| `SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity` | P052 | `SphereLib.Staging.lean_service.P052` |
| `SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity.Proof` | P052 | `SphereLib.Staging.lean_service.P052_whole` |
| `SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.Recursion` | H3TT | `SphereLib.Staging.lean_service.H3TT_tt_recursion` |
| `SphereLib.Slepian.Internal.BulkVariance.ThreeTermStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_three_term` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbEnergy` | H3WE | `SphereLib.Staging.lean_service.H3WE` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Assemble` | H3WE | `SphereLib.Staging.lean_service.H3WE_we_assemble` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs` | H3WE | `SphereLib.Staging.lean_service.H3WEDefs` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Domain` | H3WE | `SphereLib.Staging.lean_service.H3WE_we_domain` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.EnergyDeriv` | H3WE | `SphereLib.Staging.lean_service.H3WE_we_energy_deriv` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Gronwall` | H3WE | `SphereLib.Staging.lean_service.H3WE_we_gronwall` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Initial` | H3WE | `SphereLib.Staging.lean_service.H3WE_we_initial` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbEnergyStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_wkb_energy` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbResidual` | H3WR | `SphereLib.Staging.lean_service.H3WR` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Amp` | H3WR | `SphereLib.Staging.lean_service.H3WR_wr_amp` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Assemble` | H3WR | `SphereLib.Staging.lean_service.H3WR_wr_assemble` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs` | H3WR | `SphereLib.Staging.lean_service.H3WRDefs` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Identity` | H3WR | `SphereLib.Staging.lean_service.H3WR_wr_identity` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Phase` | H3WR | `SphereLib.Staging.lean_service.H3WR_wr_phase` |
| `SphereLib.Slepian.Internal.BulkVariance.WkbResidualStep` | T3 | `SphereLib.Staging.lean_service.T3_t3_wkb_residual` |
| `SphereLib.Slepian.Internal.CapComparison` | CAPCMP | `SphereLib.Staging.lean_service.CAPCMP` |
| `SphereLib.Slepian.Internal.CapComparison.Proof` | CAPCMP | `SphereLib.Staging.lean_service.CAPCMP_whole` |
| `SphereLib.Slepian.Internal.CapFormBound.Proof` | CAPFORM | `SphereLib.Staging.lean_service.CAPFORM_whole` |
| `SphereLib.Slepian.Internal.CapGram` | T1 | `SphereLib.Staging.lean_service.T1` |
| `SphereLib.Slepian.Internal.CapGram.AffineOde` | T1 | `SphereLib.Staging.lean_service.T1_t1_affine_ode` |
| `SphereLib.Slepian.Internal.CapGram.Defs` | T1 | `SphereLib.Staging.lean_service.T1Defs` |
| `SphereLib.Slepian.Internal.CapGram.RatioStep` | T1 | `SphereLib.Staging.lean_service.T1_t1_ratio_step` |
| `SphereLib.Slepian.Internal.CapGram.ShiftedCoeffStep` | T1 | `SphereLib.Staging.lean_service.T1_t1_shifted_coeff_step` |
| `SphereLib.Slepian.Internal.CapGram.ShiftedOde` | T1 | `SphereLib.Staging.lean_service.T1_t1_shifted_ode` |
| `SphereLib.Slepian.Internal.CapGram.SquareEval` | T1 | `SphereLib.Staging.lean_service.T1_t1_square_eval` |
| `SphereLib.Slepian.Internal.CapGram.TraceSum` | T1 | `SphereLib.Staging.lean_service.T1_t1_trace_sum` |
| `SphereLib.Slepian.Internal.HilbertSchmidtSplit.Proof` | HSSPLIT | `SphereLib.Staging.lean_service.HSSPLIT_whole` |
| `SphereLib.Slepian.Internal.KernelForm.Proof` | KFORM | `SphereLib.Staging.lean_service.KFORM_whole` |
| `SphereLib.Slepian.Internal.OpticalIdentity.Proof` | OPTID | `SphereLib.Staging.lean_service.OPTID_whole` |
| `SphereLib.Slepian.Internal.Reflection.Proof` | RBLOCK | `SphereLib.Staging.lean_service.RBLOCK_whole` |
| `SphereLib.Slepian.Internal.Reflection.Spectrum` | P184 | `SphereLib.Staging.lean_service.P184` |
| `SphereLib.Slepian.Internal.Reflection.Spectrum.Proof` | P184 | `SphereLib.Staging.lean_service.P184_whole` |
| `SphereLib.Slepian.Internal.SincFormBound.Proof` | SINCFORM | `SphereLib.Staging.lean_service.SINCFORM_whole` |
| `SphereLib.Slepian.Internal.SincModelMoments` | MODELLAW | `SphereLib.Staging.lean_service.MODELLAW` |
| `SphereLib.Slepian.Internal.SincModelMoments.CrossTerms.Proof` | WORDS | `SphereLib.Staging.lean_service.WORDS_whole` |
| `SphereLib.Slepian.Internal.SincModelMoments.CrossTerms.VertexBound.Proof` | P160 | `SphereLib.Staging.lean_service.P160_whole` |
| `SphereLib.Slepian.Internal.SincModelMoments.LogCoordinates.Proof` | CARLRECT | `SphereLib.Staging.lean_service.CARLRECT_whole` |
| `SphereLib.Slepian.Internal.SincModelMoments.Proof` | MODELLAW | `SphereLib.Staging.lean_service.MODELLAW_whole` |
| `SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof` | TRIM | `SphereLib.Staging.lean_service.TRIM_whole` |
| `SphereLib.Slepian.Internal.SpectralBlockLaw` | SPECBLOCK | `SphereLib.Staging.lean_service.SPECBLOCK` |
| `SphereLib.Slepian.Internal.SpectralBlockLaw.Proof` | SPECBLOCK | `SphereLib.Staging.lean_service.SPECBLOCK_whole` |
| `SphereLib.Slepian.Internal.SpectrumInUnit` | H0 | `SphereLib.Staging.formalize_H0.H0` |
| `SphereLib.Slepian.Internal.SpectrumInUnit.Defs` | H0 | `SphereLib.Staging.formalize_H0.H0Defs` |
| `SphereLib.Slepian.Internal.SphereOperator.Proof` | SPHEREOP | `SphereLib.Staging.lean_service.SPHEREOP_whole` |
| `SphereLib.Slepian.Internal.AdditionTheorem.Proof` | ADDITION | `SphereLib.Staging.lean_service.ADDITION_whole` |
| `SphereLib.Slepian.Internal.CapVariance.Proof` | CAPVAR | `SphereLib.Staging.lean_service.CAPVAR_whole` |
| `SphereLib.Slepian.Internal.GeneralVariance.Proof` | GENVAR | `SphereLib.Staging.lean_service.GENVAR_whole` |
| `SphereLib.Slepian.Internal.Zones.Spectrum.Proof` | ZH0 | `SphereLib.Staging.lean_service.ZH0_whole` |
| `SphereLib.Slepian.Internal.Zones.Spectrum` | ZH0 | `SphereLib.Staging.lean_service.ZH0` |
| `SphereLib.Analysis.Internal.FamilyMomentsToCount.Proof` | MOMCOUNT | `SphereLib.Staging.lean_service.MOMCOUNT_whole` |
| `SphereLib.Analysis.Internal.FamilyMomentsToCount` | MOMCOUNT | `SphereLib.Staging.lean_service.MOMCOUNT` |
| `SphereLib.Analysis.Internal.ComplementMoments.Proof` | ZMATRIX | `SphereLib.Staging.lean_service.ZMATRIX_whole` |
| `SphereLib.Analysis.Internal.ComplementMoments` | ZMATRIX | `SphereLib.Staging.lean_service.ZMATRIX` |
| `SphereLib.Slepian.Internal.Zones.Coupling.Proof` | ZFAR | `SphereLib.Staging.lean_service.ZFAR_whole` |
| `SphereLib.Slepian.Internal.Zones.Coupling` | ZFAR | `SphereLib.Staging.lean_service.ZFAR` |
| `SphereLib.Slepian.Internal.Zones.Reflection.Proof` | ZREFL | `SphereLib.Staging.lean_service.ZREFL_whole` |
| `SphereLib.Slepian.Internal.Zones.Reflection` | ZREFL | `SphereLib.Staging.lean_service.ZREFL` |
| `SphereLib.Slepian.Internal.Zones.CapTotalMoments.Proof` | CAPTOTMOM | `SphereLib.Staging.lean_service.CAPTOTMOM_whole` |
| `SphereLib.Slepian.Internal.Zones.CapTotalMoments` | CAPTOTMOM | `SphereLib.Staging.lean_service.CAPTOTMOM` |
| `SphereLib.Slepian.Internal.Zones.TotalMoments.Proof` | ZTOTMOM | `SphereLib.Staging.lean_service.ZTOTMOM_whole` |
| `SphereLib.Slepian.Internal.Zones.TotalMoments` | ZTOTMOM | `SphereLib.Staging.lean_service.ZTOTMOM` |
| `SphereLib.Slepian.Internal.Zones.PlungeLaw.Proof` | ZLAWG | `SphereLib.Staging.lean_service.ZLAWG_whole` |
| `SphereLib.Slepian.Internal.Zones.PlungeLaw` | ZLAWG | `SphereLib.Staging.lean_service.ZLAWG` |
| `SphereLib.Slepian.Internal.SpinBlocks.SpinZero.Proof` | SPIN0 | `SphereLib.Staging.lean_service.SPIN0_whole` |
| `SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof` | SMALLCAP | `SphereLib.Staging.lean_service.SMALLCAP_whole` |
| `SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw.Proof` | SPINLAWC | `SphereLib.Staging.lean_service.SPINLAWC_whole` |
| `SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw` | SPINLAWC | `SphereLib.Staging.lean_service.SPINLAWC` |
| `SphereLib.Slepian.Internal.SpinBlocks.Interlacing.Proof` | SPININTER | `SphereLib.Staging.lean_service.SPININTER_whole` |
| `SphereLib.Slepian.Internal.SpinBlocks.Interlacing` | SPININTER | `SphereLib.Staging.lean_service.SPININTER` |
| `SphereLib.Slepian.Internal.SpinBlocks.PlungeLaw.Proof` | SPINLAW2 | `SphereLib.Staging.lean_service.SPINLAW2_whole` (not staged: the service worker's proof file, judged by the orchestrator) |
| `SphereLib.Slepian.Internal.SpinBlocks.PlungeLaw` | SPINLAW2 | `SphereLib.Staging.lean_service.SPINLAW2` (not staged: the service worker's proof file, judged by the orchestrator) |
| `SphereLib.Slepian.Internal.KernelMoment.Proof` | MOMID | `SphereLib.Staging.lean_service.MOMID_whole` |
| `SphereLib.Slepian.Internal.VarianceAsCrossing.Proof` | PATCHGRAM | `SphereLib.Staging.lean_service.PATCHGRAM_whole` |
| `SphereLib.Slepian.Internal.SpectrumInUnit.GramQuad` | H0 | `SphereLib.Staging.formalize_H0.H0_h0_gram_quad` |
| `SphereLib.Slepian.Internal.SpectrumInUnit.Ibp` | H0 | `SphereLib.Staging.formalize_H0.H0_h0_ibp` |
| `SphereLib.Slepian.Internal.SpectrumInUnit.ShiftedPolyOrthog` | H0 | `SphereLib.Staging.formalize_H0.H0_h0_shifted_poly_orthog` |
| `SphereLib.Slepian.Internal.SpectrumInUnit.TransferCoeff` | H0 | `SphereLib.Staging.formalize_H0.H0_h0_transfer_coeff` |
| `SphereLib.Slepian.Internal.SpectrumInUnit.WeightBoundary` | H0 | `SphereLib.Staging.formalize_H0.H0_h0_weight_boundary` |
| `SphereLib.Slepian.Internal.TotalVariance` | T2 | `SphereLib.Staging.lean_service.T2` |
| `SphereLib.Slepian.Internal.TotalVariance.Arcsine` | T2 | `SphereLib.Staging.lean_service.T2_t2_arcsine` |
| `SphereLib.Slepian.Internal.TotalVariance.BandCoefs` | T2 | `SphereLib.Staging.lean_service.T2_t2_band_coefs` |
| `SphereLib.Slepian.Internal.TotalVariance.BlockCross` | T2 | `SphereLib.Staging.lean_service.T2_t2_block_cross` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueeze` | CAPSQ | `SphereLib.Staging.lean_service.CAPSQ` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Assemble` | CAPSQ | `SphereLib.Staging.lean_service.CAPSQ_cs_assemble` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.CutIntegrable` | CAPSQ | `SphereLib.Staging.lean_service.CAPSQ_cs_cut_integrable` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs` | CAPSQ | `SphereLib.Staging.lean_service.CAPSQDefs` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.DotCos` | CAPSQ | `SphereLib.Staging.lean_service.CAPSQ_cs_dot_cos` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Far` | CAPSQ | `SphereLib.Staging.lean_service.CAPSQ_cs_far` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Linearize` | CAPSQ | `SphereLib.Staging.lean_service.CAPSQ_cs_linearize` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.RhoLipschitz` | CAPSQ | `SphereLib.Staging.lean_service.CAPSQ_cs_rho_lipschitz` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Squeeze` | CAPSQ | `SphereLib.Staging.lean_service.CAPSQ_cs_squeeze` |
| `SphereLib.Slepian.Internal.TotalVariance.CapSqueezeStep` | T2 | `SphereLib.Staging.lean_service.T2_t2_cap_squeeze` |
| `SphereLib.Slepian.Internal.TotalVariance.Cd` | T2 | `SphereLib.Staging.lean_service.T2_t2_cd` |
| `SphereLib.Slepian.Internal.TotalVariance.CosParseval` | T2 | `SphereLib.Staging.lean_service.T2_t2_cos_parseval` |
| `SphereLib.Slepian.Internal.TotalVariance.CrossSum` | T2 | `SphereLib.Staging.lean_service.T2_t2_cross_sum` |
| `SphereLib.Slepian.Internal.TotalVariance.Defs` | T2 | `SphereLib.Staging.lean_service.T2Defs` |
| `SphereLib.Slepian.Internal.TotalVariance.Far` | T2 | `SphereLib.Staging.lean_service.T2_t2_far` |
| `SphereLib.Slepian.Internal.TotalVariance.Fresnel` | H2F | `SphereLib.Staging.lean_service.H2F` |
| `SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs` | H2F | `SphereLib.Staging.lean_service.H2FDefs` |
| `SphereLib.Slepian.Internal.TotalVariance.Fresnel.Final` | H2F | `SphereLib.Staging.lean_service.H2F_h2f_final` |
| `SphereLib.Slepian.Internal.TotalVariance.Fresnel.FiniteLimit` | H2F | `SphereLib.Staging.lean_service.H2F_h2f_finite_limit` |
| `SphereLib.Slepian.Internal.TotalVariance.Fresnel.GaussSplit` | H2F | `SphereLib.Staging.lean_service.H2F_h2f_gauss_split` |
| `SphereLib.Slepian.Internal.TotalVariance.Fresnel.LimitBound` | H2F | `SphereLib.Staging.lean_service.H2F_h2f_limit_bound` |
| `SphereLib.Slepian.Internal.TotalVariance.Fresnel.RootLimit` | H2F | `SphereLib.Staging.lean_service.H2F_h2f_root_limit` |
| `SphereLib.Slepian.Internal.TotalVariance.Fresnel.Subst` | H2F | `SphereLib.Staging.lean_service.H2F_h2f_subst` |
| `SphereLib.Slepian.Internal.TotalVariance.Fresnel.TailBound` | H2F | `SphereLib.Staging.lean_service.H2F_h2f_tail_bound` |
| `SphereLib.Slepian.Internal.TotalVariance.FresnelStep` | T2 | `SphereLib.Staging.lean_service.T2_t2_fresnel` |
| `SphereLib.Slepian.Internal.TotalVariance.IntegrateBudget` | T2 | `SphereLib.Staging.lean_service.T2_t2_integrate_budget` |
| `SphereLib.Slepian.Internal.TotalVariance.JDifference` | T2 | `SphereLib.Staging.lean_service.T2_t2_j_difference` |
| `SphereLib.Slepian.Internal.TotalVariance.JInitial` | T2 | `SphereLib.Staging.lean_service.T2_t2_j_initial` |
| `SphereLib.Slepian.Internal.TotalVariance.JRecurrence` | T2 | `SphereLib.Staging.lean_service.T2_t2_j_recurrence` |
| `SphereLib.Slepian.Internal.TotalVariance.KernelEstimates` | T2 | `SphereLib.Staging.lean_service.T2_t2_kernel_estimates` |
| `SphereLib.Slepian.Internal.TotalVariance.LegendreEndpoint` | T2 | `SphereLib.Staging.lean_service.T2_t2_legendre_endpoint` |
| `SphereLib.Slepian.Internal.TotalVariance.LegendreNorm` | T2 | `SphereLib.Staging.lean_service.T2_t2_legendre_norm` |
| `SphereLib.Slepian.Internal.TotalVariance.LegendreOde` | T2 | `SphereLib.Staging.lean_service.T2_t2_legendre_ode` |
| `SphereLib.Slepian.Internal.TotalVariance.LogOsc` | T2 | `SphereLib.Staging.lean_service.T2_t2_log_osc` |
| `SphereLib.Slepian.Internal.TotalVariance.Middle` | T2 | `SphereLib.Staging.lean_service.T2_t2_middle` |
| `SphereLib.Slepian.Internal.TotalVariance.ModeNormalize` | T2 | `SphereLib.Staging.lean_service.T2_t2_mode_normalize` |
| `SphereLib.Slepian.Internal.TotalVariance.ModePolynomial` | T2 | `SphereLib.Staging.lean_service.T2_t2_mode_polynomial` |
| `SphereLib.Slepian.Internal.TotalVariance.Normalize` | T2 | `SphereLib.Staging.lean_service.T2_t2_normalize` |
| `SphereLib.Slepian.Internal.TotalVariance.OpUnique` | T2 | `SphereLib.Staging.lean_service.T2_t2_op_unique` |
| `SphereLib.Slepian.Internal.TotalVariance.Orthonormal` | T2 | `SphereLib.Staging.lean_service.T2_t2_orthonormal` |
| `SphereLib.Slepian.Internal.TotalVariance.OscError` | T2 | `SphereLib.Staging.lean_service.T2_t2_osc_error` |
| `SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence` | T2 | `SphereLib.Staging.lean_service.T2_t2_poly_recurrence` |
| `SphereLib.Slepian.Internal.TotalVariance.PowerIntegrable` | T2 | `SphereLib.Staging.lean_service.T2_t2_power_integrable` |
| `SphereLib.Slepian.Internal.TotalVariance.Profile` | T2 | `SphereLib.Staging.lean_service.T2_t2_profile` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOde` | PODE | `SphereLib.Staging.lean_service.PODE` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs` | PODE | `SphereLib.Staging.lean_service.PODEDefs` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOde.DerivUnder` | PODE | `SphereLib.Staging.lean_service.PODE_po_deriv_under` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PhiIbp` | PODE | `SphereLib.Staging.lean_service.PODE_po_phi_ibp` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PolyZero` | PODE | `SphereLib.Staging.lean_service.PODE_po_poly_zero` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Project` | PODE | `SphereLib.Staging.lean_service.PODE_po_project` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOde.RhoPow` | PODE | `SphereLib.Staging.lean_service.PODE_po_rho_pow` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Smooth` | PODE | `SphereLib.Staging.lean_service.PODE_po_smooth` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Substitute` | PODE | `SphereLib.Staging.lean_service.PODE_po_substitute` |
| `SphereLib.Slepian.Internal.TotalVariance.ProjectOdeStep` | T2 | `SphereLib.Staging.lean_service.T2_t2_project_ode` |
| `SphereLib.Slepian.Internal.TotalVariance.Radialize` | RADZ | `SphereLib.Staging.lean_service.RADZ` |
| `SphereLib.Slepian.Internal.TotalVariance.Radialize.BoxSwap` | RADZ | `SphereLib.Staging.lean_service.RADZ_radz_box_swap` |
| `SphereLib.Slepian.Internal.TotalVariance.Radialize.CosSubst` | RADZ | `SphereLib.Staging.lean_service.RADZ_radz_cos_subst` |
| `SphereLib.Slepian.Internal.TotalVariance.Radialize.CutRestrict` | RADZ | `SphereLib.Staging.lean_service.RADZ_radz_cut_restrict` |
| `SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs` | RADZ | `SphereLib.Staging.lean_service.RADZDefs` |
| `SphereLib.Slepian.Internal.TotalVariance.Radialize.DotBound` | RADZ | `SphereLib.Staging.lean_service.RADZ_radz_dot_bound` |
| `SphereLib.Slepian.Internal.TotalVariance.Radialize.ParamMeasurable` | RADZ | `SphereLib.Staging.lean_service.RADZ_radz_param_measurable` |
| `SphereLib.Slepian.Internal.TotalVariance.Radialize.Regroup` | RADZ | `SphereLib.Staging.lean_service.RADZ_radz_regroup` |
| `SphereLib.Slepian.Internal.TotalVariance.Radialize.Slices` | RADZ | `SphereLib.Staging.lean_service.RADZ_radz_slices` |
| `SphereLib.Slepian.Internal.TotalVariance.RadializeStep` | T2 | `SphereLib.Staging.lean_service.T2_t2_radialize` |
| `SphereLib.Slepian.Internal.TotalVariance.SliceSwap` | T2 | `SphereLib.Staging.lean_service.T2_t2_slice_swap` |
| `SphereLib.Slepian.Internal.TotalVariance.WeightShape` | T2 | `SphereLib.Staging.lean_service.T2_t2_weight_shape` |
| `SphereLib.Slepian.Internal.TotalVariance.ZonalOde` | T2 | `SphereLib.Staging.lean_service.T2_t2_zonal_ode` |
| `SphereLib.Wigner.Internal.AssocLegendreLink` | WD | `SphereLib.Staging.lean_service.WD_assocLegendre` |
| `SphereLib.Wigner.Internal.AssocLegendreLink.Proof` | WD | `SphereLib.Staging.lean_service.WD_assocLegendre_whole` |
| `SphereLib.Wigner.Internal.Generating.Match` | WGEN | `SphereLib.Staging.lean_service.WGEN_g1_match` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality` | WORTH | `SphereLib.Wigner.Internal.WORTH` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality.Assemble` | WORTH | `SphereLib.Wigner.Internal.WORTH_wo_assemble` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality.BaseForm` | WORTH | `SphereLib.Wigner.Internal.WORTH_wo_base_form` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality.Beta` | WORTH | `SphereLib.Wigner.Internal.WORTH_wo_beta` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality.Defs` | WORTH | `SphereLib.Wigner.Internal.WORTHDefs` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality.NormStep` | WORTH | `SphereLib.Wigner.Internal.WORTH_wo_norm_step` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality.Ode` | WORTH | `SphereLib.Wigner.Internal.WORTH_wo_ode` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality.Recursion` | WORTH | `SphereLib.Wigner.Internal.WORTH_wo_recursion` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality.Smooth` | WORTH | `SphereLib.Wigner.Internal.WORTH_wo_smooth` |
| `SphereLib.Wigner.Internal.IntegralOrthogonality.Sturm` | WORTH | `SphereLib.Wigner.Internal.WORTH_wo_sturm` |
| `SphereLib.Wigner.Internal.LegendreLink` | WD | `SphereLib.Staging.lean_service.WD_legendre` |
| `SphereLib.Wigner.Internal.LegendreLink.Proof` | WD | `SphereLib.Staging.lean_service.WD_legendre_whole` |
| `SphereLib.Wigner.Internal.Recursion.Proof` | WD | `SphereLib.Wigner.Internal.WD_recursion_whole` |
| `SphereLib.Wigner.Internal.Unitarity.Proof` | WD | `SphereLib.Wigner.Internal.WD_unitary_whole` |

## Proofs copied whole from staging (topic folders)

The proofs behind the plunge-law modules (`Analysis.IntervalPlungeLaw`, `Slepian.SeparatedCaps`,
`Slepian.CrossingBounds`, `Slepian.RegionPlungeLaw`, `Slepian.CapSpectralFunctions`, `Slepian.CapEntropy`,
`Slepian.SpinInterlacing`, `Slepian.SpinLeakage`) are copies of the modules the formalization service staged, grouped
by topic under `SphereLib/Internal/<Topic>/` (`CapLaw`, `CapMoments`, `Crossing`, `Region`, `Interval`, `Spin`,
`Spectral`, `Foundations`).  `SphereLib.Internal.<Topic>.<X>` is a copy of the staged module
`SphereLib.Staging.<job>.<X>` (job `lean_service`, and `formalize_H0` for the spectrum-in-`[0,1]` steps), with the
module prefix in its name and namespace replaced; `<X>` was first the node of the proof graph (`<node>_whole` a node
proved whole, `<node>_<leaf>` a leaf of the node's blueprint, `<node>Defs` its definitions).  The topic is the set of
public modules that use the node.  These modules first lived under `SphereLib.Internal.Service.<job>.<X>`; on
2026-12-12 they received descriptive names (`<Topic>.<Result>` for a node, `<Topic>.<Result>.<Step>` for its leaves,
`<Topic>.<Result>.Defs` for its definitions).  `module_renames.json` maps every earlier module name, of either
scheme, to the current one.  `SphereLib.Internal.Foundations.LibraryPrelude` imports the
library as these proofs were checked against.  Some of these modules duplicate results also curated by topic above;
the two copies are independent.

## Prefixes inside the proofs

Lemma and definition names inside a proof carry a short prefix naming the step they belong to.  They are local to
that proof and never needed from outside.

| prefix | proof |
|---|---|
| `t1` | `Slepian.Internal.CapGram` (the block is a Gram matrix) |
| `t2`, `cs`, `radz`, `pode`, `h2f` | `Slepian.Internal.TotalVariance` and its steps `CapSqueeze`, `Radialize`, `ProjectOde`, `Fresnel` |
| `t3`, `ap`, `ce`, `cr`, `es`, `ev`, `ks`, `sl`, `tt`, `we`, `wr` | `Slepian.Internal.BulkVariance` and its steps `AdjacentPhase`, `CollarError`, `CollarRegularity`, `EquatorStirling`, `EquatorValues`, `KernelShell`, `SincLog`, `ThreeTerm`, `WkbEnergy`, `WkbResidual` |
| `capcmp` | `Slepian.Internal.CapComparison` |
| `h0` | `Slepian.Internal.SpectrumInUnit` |
| `polynomialTests` | `Analysis.Internal.MomentsToCount.PolynomialTests` |
| `wo` | `Wigner.Internal.IntegralOrthogonality` |
| `g1` | `Wigner.Internal.Generating` |
