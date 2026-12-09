.PHONY: comparator preprints lean check clean-conflicts

comparator:
	python3 scripts/check_comparator.py

preprints:
	cd preprints/01_misiurewicz_32 && latexmk -pdf manuscript.tex
	cd preprints/02_cusp_dimension && latexmk -pdf manuscript.tex
	cd preprints/03_crescent_criterion && latexmk -pdf manuscript.tex
	cd preprints/04_phase_transitions && latexmk -pdf manuscript.tex
	cd preprints/05_antiholomorphic_exterior && latexmk -pdf manuscript.tex
	cd preprints/06_transversality && latexmk -pdf manuscript.tex

lean:
	cd lean && lake exe cache get && lake build

check: comparator

clean-conflicts:
	bash scripts/strip-conflict-copies.sh lean preprints
