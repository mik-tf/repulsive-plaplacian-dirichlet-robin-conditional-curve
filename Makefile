PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := repulsive-plaplacian-dirichlet-robin-conditional-curve.pdf

.PHONY: all check c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check:
	@mkdir -p results
	$(PYTHON) -B code/verify.py > results/verify.txt
	@tail -n 3 results/verify.txt

c99: code/certify_plap_dr.c code/build_c99.sh
	@mkdir -p results
	cd code && bash build_c99.sh > ../results/c99_cert.txt

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/RepulsivePLaplacian lean/RepulsivePLaplacian.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' ! -name 'cert_O0' ! -name 'cert_O2' ! -name 'cert_san' ! -name 'out_*.txt' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf code/cert_O0 code/cert_O2 code/cert_san code/out_*.txt
