SOURCES := main.tex references.tex $(wildcard sections/*.tex appendices/*.tex) \
           ../figures/pentagon-fans.png ../figures/exceptional-tilings.png
TECTONIC ?=

.PHONY: pdf check

pdf: main.pdf

main.pdf: $(SOURCES)
ifneq ($(strip $(TECTONIC)),)
	$(TECTONIC) --keep-logs main.tex
else
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
endif

check:
	$(MAKE) -B main.pdf
	@rg -ni 'undefined|multiply defined|Overfull|LaTeX Error' main.log; test $$? -eq 1
