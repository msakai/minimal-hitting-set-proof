# Type-check the Agda development.
#
# The standard library is downloaded into _deps/ and registered through a
# project-local libraries file, so no global Agda configuration is needed.

AGDA           ?= agda
STDLIB_VERSION := 2.4
DEPS           := _deps
STDLIB_DIR     := $(DEPS)/agda-stdlib-$(STDLIB_VERSION)
LIBRARIES      := $(DEPS)/libraries

all: $(LIBRARIES)
	$(AGDA) --library-file=$(LIBRARIES) src/MinimalHittingSets.agda

$(LIBRARIES): | $(STDLIB_DIR)
	echo "$(abspath $(STDLIB_DIR))/standard-library.agda-lib" > $@
	echo "$(abspath minimal-hitting-sets.agda-lib)" >> $@

$(STDLIB_DIR):
	mkdir -p $(DEPS)
	curl -sSL https://github.com/agda/agda-stdlib/archive/refs/tags/v$(STDLIB_VERSION).tar.gz \
	  | tar xz -C $(DEPS)

clean:
	find src -name '*.agdai' -delete
	rm -rf _build

distclean: clean
	rm -rf $(DEPS)

.PHONY: all clean distclean
