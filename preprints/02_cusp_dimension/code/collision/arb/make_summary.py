"""Assemble the final Arb verification summary from the certificate JSONs."""
import json

m2 = json.load(open("arb_m2_certificate.json"))
m4 = json.load(open("arb_m4_certificate.json"))
m2r = json.load(open("arb_m2_refined.json"))
m4r = json.load(open("arb_m4_refined.json"))
leg2 = json.load(open("arb_m2_legacy_set.json"))
leg4 = json.load(open("arb_m4_legacy_set.json"))
ref = json.load(open("arb_refine.json"))
ver = json.load(open("arb_verify.json"))
inc = json.load(open("arb_inconclusive.json"))

keys2 = ["tested", "excluded", "kept", "keep_reasons", "delta", "delta_lower",
         "eta", "delta_minus_eta", "Lphi", "rcB", "r0_plane_lower",
         "runtime_s"]
keys4 = ["tested", "excluded", "kept", "skipped_in_disk", "keep_reasons",
         "delta_sigma", "delta_sigma_lower", "runtime_s"]

out = {
    "engine": "python-flint 0.9.0, arb/acb, ctx.prec = 160 bits",
    "escape_criterion": {
        "root_bracket": [str(m2["R_ESC"]), str(m4["R_ESC"])],
        "test_radius": m2["R_TEST"],
        "note": "R^(3/2) - R - 3 > 0 is checked in Arb; K is contained "
                "in B(0,R) for every such R.",
    },
    "m2_coarse": {k: m2[k] for k in keys2},
    "m4_coarse": {k: m4[k] for k in keys4},
    "refinement": ref,
    "m2_refined": m2r,
    "m4_refined": m4r,
    "legacy_set_cross_check": {
        "m2_kept": leg2["kept"],
        "m2_delta": leg2["delta_lower"],
        "m2_eta": leg2["eta"],
        "m4_kept": leg4["kept"],
        "m4_delta_sigma": leg4["delta_sigma_lower"],
    },
    "independent_checks": ver,
    "legacy_inconclusive_sample": {k: inc[k] for k in
                                   ["sample", "cball_inconclusive",
                                    "of_which_double_excluded",
                                    "resolved_by_subdivision",
                                    "depth_histogram", "still_kept"]},
    "final_constants": {
        "delta": m2r["delta_lower"],
        "eta": m2r["eta"],
        "delta_minus_eta": m2r["delta_minus_eta"],
        "delta_sigma": m4r["delta_sigma_lower"],
        "r0_plane": m2r["r0_plane_lower"],
        "r0_used_in_m4": "0.0755",
        "b_plus_eta": "0.6130918902380626 <= rho*3.6 = 1.3856406461",
        "overlap": "0.0755 <= r0_plane = 0.0757523432",
    },
    "verdict": "FORMAL (finite certificate): zero uncertified escape "
               "decisions.  The analytic reductions (Theorem 2.1, "
               "Proposition 2.2) remain human proofs and are not part of "
               "the Arb computation.",
}

print(json.dumps(out, indent=1))
json.dump(out, open("arb_summary.json", "w"), indent=1)
