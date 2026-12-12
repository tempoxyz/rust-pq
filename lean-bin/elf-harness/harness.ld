ENTRY(_start)

PHDRS
{
  phdr     PT_PHDR PHDRS FLAGS(4);
  ro       PT_LOAD FILEHDR PHDRS FLAGS(4);
  rx       PT_LOAD FLAGS(5);
  bss      PT_LOAD FLAGS(6);
  eh_frame PT_GNU_EH_FRAME FLAGS(4);
  stack    PT_GNU_STACK FLAGS(6);
}

SECTIONS
{
  . = 0x200000 + SIZEOF_HEADERS;

  .rodata 0x200190 : {
    *(.rodata .rodata.*)
  } :ro

  .eh_frame_hdr : ALIGN(4) {
    *(.eh_frame_hdr .eh_frame_hdr.*)
  } :ro :eh_frame

  .eh_frame : ALIGN(8) {
    *(.eh_frame .eh_frame.*)
  } :ro

  .text 0x212de0 : {
    *(EXCLUDE_FILE(*sha256_compress.o) .text .text.*)
    *sha256_compress.o(.text .text.*)
  } :rx

  .rxdata : ALIGN(16) {
    *(.rxdata .rxdata.*)
  } :rx

  .bss 0x244638 (NOLOAD) : {
    *(.bss .bss.*)
    *(COMMON)
  } :bss

  /DISCARD/ : {
    *(.note.*)
  }
}
